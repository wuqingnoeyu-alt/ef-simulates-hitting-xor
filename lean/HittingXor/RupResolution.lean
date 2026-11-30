import HittingXor.ErKernel

namespace HittingXor.ER

def resolvent (positiveFirst : Bool) (a b : Clause) : Clause :=
  if positiveFirst then a ++ b else b ++ a

/-- A reusable, append-only sequence of resolution and weakening steps.
    The tail can refer to every earlier clause without copying its derivation. -/
inductive Trace : Cnf → Cnf → Type
  | nil {f} : Trace f f
  | weak {f g a b} :
      a ∈ f → (∀ l, l ∈ a → l ∈ b) →
      Trace (b :: f) g → Trace f g
  | res {f g v a b} {s : Bool} :
      (v,s) :: a ∈ f → (v,!s) :: b ∈ f →
      Trace (resolvent s a b :: f) g → Trace f g

/-- Number of additions; both pivot orientations use the same kernel rule. -/
def Trace.cost : Trace f g → Nat
  | .nil => 0
  | .weak _ _ t => 1 + t.cost
  | .res _ _ t => 1 + t.cost

def Trace.thenDo (t : Trace f g) (u : Trace g h) : Trace f h :=
  match t with
  | .nil => u
  | .weak ha hs rest => .weak ha hs (rest.thenDo u)
  | .res ha hb rest => .res ha hb (rest.thenDo u)

theorem Trace.costThen (t : Trace f g) (u : Trace g h) :
    (t.thenDo u).cost = t.cost + u.cost := by
  induction t with
  | nil => simp [thenDo, cost]
  | weak _ _ _ ih => simp [thenDo, cost, ih, Nat.add_assoc]
  | res _ _ _ ih => simp [thenDo, cost, ih, Nat.add_assoc]

theorem Trace.keep (t : Trace f g) (c : Clause) (h : c ∈ f) : c ∈ g := by
  induction t with
  | nil => exact h
  | weak _ _ _ ih => exact ih (List.mem_cons_of_mem _ h)
  | res _ _ _ ih => exact ih (List.mem_cons_of_mem _ h)

def Trace.close (t : Trace f g) (r : Refutation g) : Refutation f :=
  match t with
  | .nil => r
  | .weak ha hs rest => .weaken ha hs (rest.close r)
  | @Trace.res _ _ _ _ _ s ha hb rest =>
    match s with
    | true => .resolve ha hb (rest.close r)
    | false => .resolve hb ha (rest.close r)

private theorem inConsAppend (l x : Lit) (a b : Clause) :
    x ∈ a ++ l :: b → x ∈ l :: (a ++ b) := by
  simp [List.mem_append, or_assoc, or_left_comm, or_comm]

private theorem reorder (x : Lit) (s : Bool) (a b c : Clause) :
    x ∈ resolvent s (a ++ b) c → x ∈ (a ++ c) ++ b := by
  cases s <;> simp [resolvent, List.mem_append, or_assoc, or_left_comm, or_comm]

private theorem discharge
    (out target keep todo : Clause) (ctx : Cnf)
    (hk : ∀ l ∈ keep, l ∈ out ++ target)
    (hsrc : keep ++ todo ∈ ctx)
    (hb : ∀ l ∈ todo, l ∈ target ∨ (flip l :: target) ∈ ctx) :
    ∃ g, ∃ t : Trace ctx g, out ++ target ∈ g ∧ t.cost ≤ 3 * todo.length + 1 := by
  induction todo generalizing ctx keep with
  | nil =>
    have hsrc' : keep ∈ ctx := by simpa using hsrc
    let t : Trace ctx ((out ++ target) :: ctx) := .weak hsrc' hk .nil
    exact ⟨_, t, by simp, Nat.le_refl _⟩
  | cons l rest ih =>
    have hit := hb l (by simp)
    have ht (x : Lit) (hx : x ∈ rest) : x ∈ target ∨ (flip x :: target) ∈ ctx :=
      hb x (List.mem_cons_of_mem _ hx)
    by_cases hl : l ∈ target
    · have hnew (x : Lit) (hx : x ∈ keep ++ [l]) : x ∈ out ++ target := by
        rcases List.mem_append.mp hx with hx | hx
        · exact hk x hx
        · simp only [List.mem_singleton] at hx
          subst x
          exact List.mem_append.mpr (Or.inr hl)
      have hs : (keep ++ [l]) ++ rest ∈ ctx := by simpa [List.append_assoc] using hsrc
      obtain ⟨g, t, hm, hlen⟩ := ih (keep ++ [l]) ctx hnew hs ht
      exact ⟨g,t,hm,by simp only [List.length_cons]; omega⟩
    · have hunit : flip l :: target ∈ ctx := hit.resolve_left hl
      obtain ⟨v,s⟩ := l
      let oriented : Clause := (v,s) :: (keep ++ rest)
      let body : Clause := resolvent s (keep ++ rest) target
      let new : Clause := (keep ++ target) ++ rest
      let add : Trace ctx (new :: body :: oriented :: ctx) :=
        .weak hsrc (fun x h => inConsAppend (v,s) x keep rest h)
          (.res (by simp [oriented]) (List.mem_cons_of_mem _ hunit)
            (.weak (by simp [body]) (fun x h => reorder x s keep rest target h) .nil))
      have hnew (x : Lit) (hx : x ∈ keep ++ target) : x ∈ out ++ target := by
        rcases List.mem_append.mp hx with hx | hx
        · exact hk x hx
        · exact List.mem_append.mpr (Or.inr hx)
      have hrest (x : Lit) (hx : x ∈ rest) :
          x ∈ target ∨ (flip x :: target) ∈ new :: body :: oriented :: ctx :=
        (ht x hx).imp_right (add.keep _)
      obtain ⟨g,t,hm,hcost⟩ := ih (keep ++ target) (new :: body :: oriented :: ctx)
        hnew (by simp [new]) hrest
      refine ⟨g,add.thenDo t,hm,?_⟩
      rw [Trace.costThen]
      have ha : add.cost = 3 := rfl
      simp only [List.length_cons]
      omega

/-- A source clause with all non-output literals falsified by target
    assumptions or earlier forced units. No semantic implication rule. -/
structure Reason (f : Cnf) (target forced out : Clause) where
  blockers : Clause
  source : out ++ blockers ∈ f
  blocked : ∀ l ∈ blockers, l ∈ target ∨ flip l ∈ forced

inductive Trail (f : Cnf) (target : Clause) : Clause → Type
  | empty : Trail f target []
  | push {us u} : Trail f target us → Reason f target us [u] → Trail f target (u :: us)

def Trail.work : Trail f c us → Nat
  | .empty => 0
  | .push earlier reason => earlier.work + 3 * reason.blockers.length + 1

private theorem replay (p : Trail f c us) :
    ∃ g, ∃ t : Trace f g, (∀ u ∈ us, u :: c ∈ g) ∧ t.cost ≤ p.work := by
  induction p with
  | empty => exact ⟨f,.nil,by simp,Nat.le_refl _⟩
  | @push us u prev reason ih =>
    obtain ⟨g,t,haveUnits,ht⟩ := ih
    have src := t.keep _ reason.source
    have blocked (l : Lit) (hl : l ∈ reason.blockers) :
        l ∈ c ∨ (flip l :: c) ∈ g :=
      (reason.blocked l hl).imp_right (haveUnits _)
    obtain ⟨g',t',hc',ht'⟩ := discharge [u] c [u] reason.blockers g
      (fun l hl => List.mem_append.mpr (Or.inl hl)) src blocked
    refine ⟨g',t.thenDo t',?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hc'
      · exact t'.keep _ (haveUnits _ hv)
    · rw [Trace.costThen]
      simp only [Trail.work]
      omega

theorem Trail.replayUnits (p : Trail f [] us) :
    ∃ g, ∃ t : Trace f g, (∀ u ∈ us, [u] ∈ g) ∧ t.cost ≤ p.work :=
  replay p

/-- A unit-propagation witness for RUP can be expanded into pure resolution
    with weakening. The bound counts steps with reusable earlier clauses. -/
theorem rupResolution (trail : Trail f target us) (conflict : Reason f target us []) :
    ∃ g, ∃ t : Trace f g, target ∈ g ∧
      t.cost ≤ trail.work + 3 * conflict.blockers.length + 1 := by
  obtain ⟨g,t,avail,ht⟩ := replay trail
  have src := t.keep _ conflict.source
  have blocked (l : Lit) (hl : l ∈ conflict.blockers) :
      l ∈ target ∨ (flip l :: target) ∈ g :=
    (conflict.blocked l hl).imp_right (avail _)
  obtain ⟨g',t',hc,ht'⟩ := discharge [] target [] conflict.blockers g (by simp) src blocked
  refine ⟨g',t.thenDo t',hc,?_⟩
  rw [Trace.costThen]
  omega

def Refutation.steps : Refutation f → Nat
  | .done _ => 0
  | .resolve _ _ rest => 1 + rest.steps
  | .weaken _ _ rest => 1 + rest.steps
  | .gate _ _ _ rest => 1 + rest.steps
  | .truth _ rest => 1 + rest.steps

theorem Trace.closeSteps (t : Trace f g) (r : Refutation g) :
    (t.close r).steps = t.cost + r.steps := by
  induction t with
  | nil => simp [close, cost]
  | weak _ _ _ ih => simp [close, cost, Refutation.steps, ih, Nat.add_assoc]
  | @res _ _ _ _ _ s _ _ _ ih =>
    cases s <;> simp [close, cost, Refutation.steps, ih, Nat.add_assoc]

/-- An empty target gives a checked pure-kernel refutation with an explicit
    bound linear in the size of the supplied unit-reason witness. -/
theorem rupEmpty (trail : Trail f [] us) (conflict : Reason f [] us []) :
    ∃ r : Refutation f, r.steps ≤ trail.work + 3 * conflict.blockers.length + 1 := by
  obtain ⟨g,t,h,sz⟩ := rupResolution trail conflict
  let r : Refutation g := .done h
  refine ⟨t.close r, ?_⟩
  rw [Trace.closeSteps]
  simpa [r, Refutation.steps] using sz

/-- Eliminate a linked original clause using the syntactic falsifier
    implications, preserving the hit wire as a one-literal conclusion. -/
theorem rejectLinkedClause (hit : Nat) (src : Clause) (mem : src ∈ f)
    (falsifies : ∀ l ∈ src, [flip l,(hit,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(hit,false)] ∈ g ∧ t.cost ≤ 3*src.length+1 :=
  discharge [] [(hit,false)] [] src f (by simp) mem
    (fun l hl => Or.inr (falsifies l hl))

end HittingXor.ER
