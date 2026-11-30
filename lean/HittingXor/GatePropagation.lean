import HittingXor.Circuit

namespace HittingXor.ER

def forcedOn.mono (h : forcedOn c us l) (inc : forall x, x ∈ us -> x ∈ vs) :
    forcedOn c vs l := h.imp_right (inc l)

def GateEvaluations.embed (p : GateEvaluations f c us) (inc : forall d, d ∈ f -> d ∈ g) :
    GateEvaluations g c us :=
  match p with
  | .empty => .empty
  | .push q r h => .push (q.embed inc) (r.embed inc) (by simpa only [Reason.embed] using h)

def signedValue (v : Valuation) (l : Lit) : Bool :=
  v l.1 == l.2

def evaluateAnd (v : Valuation) (n : Nat) (a b : Lit) : Valuation :=
  fun i => if i = n then signedValue v a && signedValue v b else v i

private theorem forcedTrue {v : Valuation} {l : Lit}
    (h : forcedOn c us (l.1,v l.1)) (hv : signedValue v l = true) :
    forcedOn c us l := by
  obtain ⟨i,s⟩ := l
  cases hi : v i <;> cases s <;> simp_all [signedValue]

private theorem forcedFalse {v : Valuation} {l : Lit}
    (h : forcedOn c us (l.1,v l.1)) (hv : signedValue v l = false) :
    forcedOn c us (flip l) := by
  obtain ⟨i,s⟩ := l
  cases hi : v i <;> cases s <;> simp_all [signedValue, flip]

private def withOutput (r : Reason f c us out) (e : out = out') : Reason f c us out' :=
  ⟨r.blockers, e ▸ r.source, r.blocked⟩

private def evaluateReason (v : Valuation) (a b : Lit)
    (ha : forcedOn c us (a.1,v a.1)) (hb : forcedOn c us (b.1,v b.1)) :
    {r : Reason (ext n a b ++ f) c us [(n,evaluateAnd v n a b n)] //
      r.blockers.length ≤ 2} := by
  cases ea : signedValue v a <;> cases eb : signedValue v b
  · let r := andFalse n a (f := ext n a b ++ f) (by simp [ext]) (forcedFalse ha ea)
    exact ⟨withOutput r (by simp [evaluateAnd,ea]), (show 1 ≤ 2 from by decide)⟩
  · let r := andFalse n a (f := ext n a b ++ f) (by simp [ext]) (forcedFalse ha ea)
    exact ⟨withOutput r (by simp [evaluateAnd,ea]), (show 1 ≤ 2 from by decide)⟩
  · let r := andFalse n b (f := ext n a b ++ f) (by simp [ext]) (forcedFalse hb eb)
    exact ⟨withOutput r (by simp [evaluateAnd,eb]), (show 1 ≤ 2 from by decide)⟩
  · let r := andTrue n a b (f := ext n a b ++ f) (by simp [ext]) (forcedTrue ha ea) (forcedTrue hb eb)
    exact ⟨withOutput r (by simp [evaluateAnd,ea,eb]), (show 2 ≤ 2 from by decide)⟩

def Circuit.evaluate (p : Circuit n k) (v : Valuation) : Valuation :=
  match p with
  | .stop => v
  | @Circuit.gate n _ a b _ _ rest => rest.evaluate (evaluateAnd v n a b)

/-- Track explicitly the wires that can be propagated from the target. A gate
    is skipped when either of its inputs is outside the tracked subcircuit. -/
def Circuit.available (p : Circuit n k) (known : Nat -> Bool) : Nat -> Bool :=
  match p with
  | .stop => known
  | @Circuit.gate n _ a b _ _ rest =>
    rest.available (fun i => if i = n then known a.1 && known b.1 else known i)

theorem Circuit.evaluateBelow (p : Circuit n k) (v : Valuation) (hi : i < n) :
    p.evaluate v i = v i := by
  induction p generalizing v with
  | stop => rfl
  | @gate n k a b ha hb rest ih =>
    rw [evaluate, ih _ (by omega)]
    simp [evaluateAnd, Nat.ne_of_lt hi]

theorem Circuit.availableBelow (p : Circuit n k) (known : Nat -> Bool) (hi : i < n) :
    p.available known i = known i := by
  induction p generalizing known with
  | stop => rfl
  | @gate n k a b ha hb rest ih =>
    rw [available, ih _ (by omega)]
    simp [Nat.ne_of_lt hi]

/-- Source clauses and unit reasons are constructed in gate order from the
    circuit; they are not assumptions of this bridge. -/
theorem Circuit.propagate (p : Circuit n k) (v : Valuation) (known : Nat -> Bool)
    (g : GateEvaluations f c us)
    (h : forall i, known i = true -> forcedOn c us (i,v i))
    (hg : forall i, n ≤ i -> known i = true -> (i,v i) ∈ us) :
    ∃ vs, ∃ _out : GateEvaluations (p.output f) c vs,
      vs.length + n ≤ us.length + k ∧
      (forall i, p.available known i = true -> forcedOn c vs (i,p.evaluate v i)) ∧
      (forall i, n ≤ i -> p.available known i = true -> (i,p.evaluate v i) ∈ vs) ∧
      (forall l, l ∈ us -> l ∈ vs) := by
  induction p generalizing f v known us with
  | stop => exact ⟨us,g,by omega,h,hg,fun _ hm => hm⟩
  | @gate n k a b _ _ rest ih =>
    let g' := g.embed (g := ext n a b ++ f) (fun _ hm => List.mem_append.mpr (Or.inr hm))
    let next := evaluateAnd v n a b
    let known' := fun i => if i = n then known a.1 && known b.1 else known i
    by_cases ready : (known a.1 && known b.1) = true
    · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ready
      let r := evaluateReason (n := n) (f := f) v a b (h _ ha) (h _ hb)
      let step := GateEvaluations.push g' r.val r.property
      have hh (i : Nat) (hi : known' i = true) :
          forcedOn c ((n,next n) :: us) (i,next i) := by
        by_cases ei : i = n
        · subst i
          exact Or.inr (by simp)
        · have hu := h i (by simpa [known', ei] using hi)
          simpa [next, evaluateAnd, ei] using hu.mono (fun _ hmem => List.mem_cons_of_mem _ hmem)
      have gg (i : Nat) (hi : n+1 ≤ i) (hk : known' i = true) :
          (i,next i) ∈ (n,next n) :: us := by
        have ne : i ≠ n := by omega
        apply List.mem_cons_of_mem
        simpa [next, evaluateAnd, ne] using hg i (by omega) (by simpa [known', ne] using hk)
      obtain ⟨vs,out,sz,hout,hm,keep⟩ := ih next known' step hh gg
      refine ⟨vs,out,by simp only [List.length_cons] at sz; omega,hout,?_,?_⟩
      · intro i hni hk
        by_cases ei : i = n
        · subst i
          change (n,rest.evaluate next n) ∈ vs
          rw [rest.evaluateBelow next (by omega)]
          exact keep _ (List.mem_cons_self ..)
        · exact hm i (by omega) hk
      · exact fun l hl => keep l (List.mem_cons_of_mem _ hl)
    · have hh (i : Nat) (hi : known' i = true) : forcedOn c us (i,next i) := by
        by_cases ei : i = n
        · have hf : (known a.1 && known b.1) = true := by simpa [known', ei] using hi
          exact (ready hf).elim
        · simpa [next, evaluateAnd, ei] using h i (by simpa [known', ei] using hi)
      have gg (i : Nat) (hi : n+1 ≤ i) (hk : known' i = true) : (i,next i) ∈ us := by
        have ne : i ≠ n := by omega
        simpa [next, evaluateAnd, ne] using hg i (by omega) (by simpa [known', ne] using hk)
      obtain ⟨vs,out,sz,hout,hm,keep⟩ := ih next known' g' hh gg
      refine ⟨vs,out,by omega,hout,?_,keep⟩
      intro i hni hk
      by_cases ei : i = n
      · subst i
        change rest.available known' n = true at hk
        rw [rest.availableBelow known' (by omega)] at hk
        exact (ready (by simpa [known'] using hk)).elim
      · exact hm i (by omega) hk

private def deniedFromTrail (out : GateEvaluations f c us) (hm : l ∈ us) (hd : l ∈ c) :
    {r : Reason f c us [] // r.blockers.length ≤ 3} :=
  match out with
  | .empty => False.elim (by simp at hm)
  | @GateEvaluations.push _ _ prev u q r hr => by
    by_cases he : l = u
    · subst u
      let old := r.denied hd
      refine ⟨⟨old.blockers,old.source,fun x hx =>
        (old.blocked x hx).imp_right (List.mem_cons_of_mem l)⟩,?_⟩
      change (l :: r.blockers).length ≤ 3
      simp only [List.length_cons]
      omega
    · have hp := (List.mem_cons.mp hm).resolve_left he
      let prior := deniedFromTrail q hp hd
      exact ⟨⟨prior.val.blockers, prior.val.source, fun x hx =>
        (prior.val.blocked x hx).imp_right (List.mem_cons_of_mem u)⟩,prior.property⟩

/-- Close an implication once its denied conclusion occurs on a checked
    gate propagation trail. -/
theorem GateEvaluations.close (p : GateEvaluations f c us) (seen : lit ∈ us) (denied : lit ∈ c) :
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 7*us.length+10 := by
  let r := deniedFromTrail p seen denied
  obtain ⟨g,t,mem,cost⟩ := rupResolution p.trail r.val
  have a := p.linearBudget
  have b := r.property
  exact ⟨g,t,mem,by omega⟩

/-- For a local assignment, generate the cut leaf from actual gate
    definitions when the propagation contradicts a literal of the goal.
    Only newly allocated wires can witness the final conflict. -/
theorem Circuit.conflictLeaf (p : Circuit n k) (v : Valuation) (known : Nat -> Bool)
    (h : forall i, known i = true -> flip (i,v i) ∈ c)
    (bounded : forall i, known i = true -> i < n)
    (hi : n ≤ i) (ok : p.available known i = true) (denied : (i,p.evaluate v i) ∈ c) :
    ∃ leaf : Cut (p.output f) c, leaf.within d (7*(k-n)+10) := by
  obtain ⟨us,out,sz,_,hit,_⟩ := p.propagate v known
    (GateEvaluations.empty (f := f) (target := c))
    (fun i hk => Or.inl (h i hk)) (by
      intro j hj hk
      have hlt := bounded j hk
      omega)
  let r := deniedFromTrail out (hit i hi ok) denied
  refine ⟨.leaf out.trail r.val, ?_⟩
  have hc := out.linearBudget
  have hr := r.property
  simp only [List.length_nil, Nat.zero_add] at sz
  change out.trail.work + 3*r.val.blockers.length + 1 ≤ _
  omega

/-- Close a branch using an earlier clause, justified by the actual gate
    reasons from this branch. This permits a state proof to cite its
    previously derived invariant rather than copy its derivation. -/
theorem Circuit.premiseLeaf (p : Circuit n k) (v : Valuation) (known : Nat -> Bool)
    (h : forall i, known i = true -> flip (i,v i) ∈ c)
    (bounded : forall i, known i = true -> i < n)
    (src : q ∈ p.output f) (hq : q.length ≤ w)
    (falseOn : forall l, l ∈ q -> p.available known l.1 = true ∧
      p.evaluate v l.1 = (!l.2)) :
    ∃ leaf : Cut (p.output f) c, leaf.within d (7*(k-n) + 3*w + 1) := by
  obtain ⟨us,out,sz,forced,_,_⟩ := p.propagate v known
    (GateEvaluations.empty (f := f) (target := c))
    (fun i hk => Or.inl (h i hk)) (by
      intro j hj hk
      have hlt := bounded j hk
      omega)
  let r : Reason (p.output f) c us [] := ⟨q, src, by
    intro l hl
    obtain ⟨ok,eq⟩ := falseOn l hl
    have hp := forced l.1 ok
    rw [eq] at hp
    simpa [forcedOn,flip,flipFlip] using hp⟩
  refine ⟨.leaf out.trail r, ?_⟩
  have hc := out.linearBudget
  simp only [List.length_nil, Nat.zero_add] at sz
  change out.trail.work + 3*q.length + 1 ≤ _
  omega


theorem Circuit.evaluateThen (p : Circuit n m) (q : Circuit m k) (v : Valuation) :
    (p.thenDo q).evaluate v = q.evaluate (p.evaluate v) := by
  induction p generalizing v with
  | stop => rfl
  | gate _ _ _ _ _ ih => exact ih q _
end HittingXor.ER
