import HittingXor.StateClauses

namespace HittingXor.ER

/-- Conditional equality of existing wire IDs. The list contains the
    negations of the guards, as they appear in the emitted clauses. -/
def GuardedWireEq (f : Cnf) (conds : Clause) (a b : Nat) : Prop :=
  a = b ∨ ∀ bit : Bool, conds ++ [(a,!bit),(b,bit)] ∈ f

/-- Equality of signed literals can be consumed as an implication in either
    direction. A shared literal requires no synthetic tautology. -/
def GuardedLitImp (f : Cnf) (conds : Clause) (a b : Lit) : Prop :=
  a = b ∨ conds ++ [flip a,b] ∈ f

theorem GuardedLitImp.fromWire (eq : GuardedWireEq f conds a b) (s : Bool) :
    GuardedLitImp f conds (a,s) (b,s) :=
  eq.imp (fun h => congrArg (fun j => (j,s)) h) (fun h => h s)

theorem GuardedLitImp.keep (eq : GuardedLitImp f conds a b) (t : Trace f g) :
    GuardedLitImp g conds a b :=
  eq.imp_right (t.keep _)

theorem guardedAndSignedForward (conds : Clause) (p q : Nat) (a b a' b' : Lit)
    (ca : GuardedLitImp f conds a a') (cb : GuardedLitImp f conds b b')
    (lGate : ∀ c ∈ ext p a b, c ∈ f) (rGate : ∀ c ∈ ext q a' b', c ∈ f)
    (init : Valuation)
    (consistent : ∀ l ∈ conds ++ [(p,false),(q,true)], init l.1 = !l.2) :
    ∃ g, ∃ t : Trace f g, conds ++ [(p,false),(q,true)] ∈ g ∧
      t.cost + 2 ≤ (3*(conds.length+3)+3)*16 := by
  let goal : Clause := conds ++ [(p,false),(q,true)]
  let xs := [a.1,b.1,a'.1,b'.1]
  have scopeLin (l : Lit) (hl : l ∈ conds) : l.1 ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l,List.mem_append.mpr (Or.inl hl),rfl⟩))
  have scopeP : p ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(p,false),by simp [goal],rfl⟩))
  have scopeQ : q ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(q,true),by simp [goal],rfl⟩))
  obtain ⟨g,t,hm,tc⟩ := emitPinnedClause (f := f) (c := goal) (w := conds.length+3)
    xs init consistent (by
    intro v bad
    have hp : v p = true := bad (p,false) (by simp [goal])
    have hq : v q = false := bad (q,true) (by simp [goal])
    have hcond (l : Lit) (hl : l ∈ conds) : v l.1 = !l.2 :=
      bad l (List.mem_append.mpr (Or.inl hl))
    have contrary {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all
    have failed (x y : Lit) (expected : v x.1 = x.2) (wrong : v y.1 ≠ y.2)
        (hx : x.1 ∈ xs) (hy : y.1 ∈ xs) (imp : GuardedLitImp f conds x y) :
        ∃ c ∈ f, c.length ≤ conds.length + 3 ∧
          ∀ l ∈ c, l.1 ∈ xs ++ goal.map Prod.fst ∧ v l.1 = !l.2 := by
      rcases imp with same | h
      · exact False.elim (wrong (same ▸ expected))
      · refine ⟨_,h,by simp,?_⟩
        intro l hl
        rcases List.mem_append.mp hl with hc | hc
        · exact ⟨scopeLin l hc,hcond l hc⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with rfl|rfl
          · exact ⟨by simp [flip,hx],by simpa [flip] using expected⟩
          · exact ⟨by simp [hy],contrary wrong⟩
    by_cases ha : v a.1 = a.2
    · by_cases hb : v b.1 = b.2
      · by_cases hra : v a'.1 = a'.2
        · by_cases hrb : v b'.1 = b'.2
          · refine ⟨[(q,true),flip a',flip b'],rGate _ (by simp [ext]),by simp,?_⟩
            intro l hl
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨scopeQ,hq⟩
            · exact ⟨by simp [xs,flip],by simpa [flip] using hra⟩
            · exact ⟨by simp [xs,flip],by simpa [flip] using hrb⟩
          · exact failed b b' hb hrb (by simp [xs]) (by simp [xs]) cb
        · exact failed a a' ha hra (by simp [xs]) (by simp [xs]) ca
      · refine ⟨[(p,false),b],lGate _ (by simp [ext]),by simp,?_⟩
        intro l hl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨scopeP,hp⟩
        · exact ⟨by simp [xs],contrary hb⟩
    · refine ⟨[(p,false),a],lGate _ (by simp [ext]),by simp,?_⟩
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨scopeP,hp⟩
      · exact ⟨by simp [xs],contrary ha⟩
    )
  exact ⟨g,t,hm,tc⟩

-- Each signed equality is written with an explicit phase relative to its
-- literal. An output itself is positive, even when its operands are not.
def Lit.phase (a : Lit) (b : Bool) : Lit := (a.1,a.2 == b)

def GuardedLitEq (f : Cnf) (conds : Clause) (a b : Lit) : Prop :=
  a = b ∨ ∀ bit : Bool, conds ++ [Lit.phase a (!bit),Lit.phase b bit] ∈ f

theorem GuardedLitEq.keep (eq : GuardedLitEq f conds a b) (t : Trace f g) :
    GuardedLitEq g conds a b :=
  eq.imp_right (fun h bit => t.keep _ (h bit))

theorem GuardedLitEq.polar (eq : GuardedLitEq f conds a b) (s : Bool) :
    GuardedLitEq f conds (Lit.phase a s) (Lit.phase b s) := by
  rcases eq with eq | rule
  · exact Or.inl (congrArg (fun a => Lit.phase a s) eq)
  · right
    intro bit
    have phase (l : Lit) (x y : Bool) : Lit.phase (Lit.phase l x) y = Lit.phase l (x == y) := by
      obtain ⟨i,z⟩ := l
      cases z <;> cases x <;> cases y <;> rfl
    have notPhase : (s == !bit) = !(s == bit) := by cases s <;> cases bit <;> rfl
    rw [phase,phase,notPhase]
    exact rule (s == bit)

theorem GuardedLitEq.forward (eq : GuardedLitEq f conds a b) :
    GuardedLitImp f conds a b := by
  refine eq.imp id (fun r => ?_)
  obtain ⟨x,a⟩ := a
  obtain ⟨y,b⟩ := b
  cases a <;> cases b <;> exact r true

/-- Flip a signed equality's orientation by weakening, with no fresh IDs. -/
theorem GuardedLitEq.symm (eq : GuardedLitEq f conds a b) :
    ∃ g, ∃ t : Trace f g, GuardedLitEq g conds b a ∧ t.cost ≤ 2 := by
  rcases eq with eq | rule
  · exact ⟨f,.nil,Or.inl eq.symm,Nat.zero_le _⟩
  · let target (bit : Bool) := conds ++ [Lit.phase b (!bit),Lit.phase a bit]
    have entry (bit : Bool) : ∃ g, ∃ t : Trace f g, target bit ∈ g ∧ t.cost ≤ 1 := by
      have sub : ∀ l ∈ conds ++ [Lit.phase a (!(!bit)),Lit.phase b (!bit)], l ∈ target bit := by
        intro l h
        simp only [target,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Bool.not_not] at h ⊢
        exact h.imp_right Or.symm
      exact ⟨_,.weak (rule (!bit)) sub .nil,List.mem_cons_self ..,Nat.le_refl _⟩
    obtain ⟨g,t,h,tc⟩ := deriveBatch f [target false,target true] 1 (by
      intro c hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact entry false
      · exact entry true)
    exact ⟨g,t,Or.inr (fun bit => by
      change target bit ∈ g
      exact h _ (by cases bit <;> simp)),by simpa using tc⟩

theorem GuardedLitEq.toWire (eq : GuardedLitEq f conds (a,true) (b,true)) :
    GuardedWireEq f conds a b := by
  rcases eq with h | h
  · exact Or.inl (congrArg Prod.fst h)
  · right
    intro bit
    simpa [Lit.phase] using h bit

theorem GuardedLitEq.fromWire (eq : GuardedWireEq f conds a b) :
    GuardedLitEq f conds (a,true) (b,true) := by
  rcases eq with h | h
  · exact Or.inl (by rw [h])
  · right
    intro bit
    simpa [Lit.phase] using h bit


theorem guardedAndSignedCongruence (conds : Clause) (p q : Nat) (a b a' b' : Lit)
    (ca : GuardedLitEq f conds a a') (cb : GuardedLitEq f conds b b')
    (lGate : ∀ c ∈ ext p a b, c ∈ f) (rGate : ∀ c ∈ ext q a' b', c ∈ f)
    (distinct : p ≠ q)
    (fresh : ∀ l ∈ conds, l.1 ≠ p ∧ l.1 ≠ q)
    (v : Valuation) (fixed : ∀ l ∈ conds, v l.1 = !l.2) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds p q ∧
      t.cost ≤ 2*((3*(conds.length+3)+3)*16)+1 := by
  have pins (left right : Nat) (different : left ≠ right)
      (new : ∀ l ∈ conds, l.1 ≠ left ∧ l.1 ≠ right) :
      ∃ val : Valuation, ∀ l ∈ conds ++ [(left,false),(right,true)], val l.1 = !l.2 := by
    let val : Valuation := fun j => if j = left then true else if j = right then false else v j
    refine ⟨val,?_⟩
    intro l hl
    rcases List.mem_append.mp hl with hm | hs
    · obtain ⟨a,b⟩ := new l hm
      simpa [val,a,b] using fixed l hm
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl
      · simp [val]
      · simp [val,Ne.symm different]
  obtain ⟨vF,hF⟩ := pins p q distinct fresh
  obtain ⟨vR,hR⟩ := pins q p (Ne.symm distinct) (fun l hl => ⟨(fresh l hl).2,(fresh l hl).1⟩)
  obtain ⟨g,t,forward,szF⟩ := guardedAndSignedForward conds p q a b a' b' ca.forward cb.forward lGate rGate vF hF
  obtain ⟨g1,r1,caR,sz1⟩ := (ca.keep t).symm
  obtain ⟨g2,r2,cbR,sz2⟩ := ((cb.keep t).keep r1).symm
  let sofar := t.thenDo (r1.thenDo r2)
  obtain ⟨g3,z,reverse,szR⟩ := guardedAndSignedForward conds q p a' b' a b
    (caR.keep r2).forward cbR.forward (fun c hc => sofar.keep _ (rGate c hc))
    (fun c hc => sofar.keep _ (lGate c hc)) vR hR
  let backward : Clause := conds ++ [(p,true),(q,false)]
  have sub : ∀ l ∈ conds ++ [(q,false),(p,true)], l ∈ backward := by
    intro l hl
    simp only [backward,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hl ⊢
    exact hl.imp_right Or.symm
  let normal : Trace g3 (backward :: g3) := .weak reverse sub .nil
  refine ⟨_,sofar.thenDo (z.thenDo normal),Or.inr ?_,?_⟩
  · intro bit
    cases bit
    · exact List.mem_cons_self ..
    · exact normal.keep _ (z.keep _ (r2.keep _ (r1.keep _ forward)))
  · simp only [sofar,Trace.costThen]
    have one : normal.cost = 1 := rfl
    rw [one]
    omega

/-- Transport one implication between actual AND gate outputs. Only the
    four input wires are split; guard literals and outputs are pinned.
    Shared input IDs do not need synthetic equality premises. -/
theorem guardedAndForward (conds : Clause) (p q : Nat) (a b a' b' : Lit)
    (asign : a.2 = a'.2) (bsign : b.2 = b'.2)
    (ca : GuardedWireEq f conds a.1 a'.1) (cb : GuardedWireEq f conds b.1 b'.1)
    (lGate : ∀ c ∈ ext p a b, c ∈ f) (rGate : ∀ c ∈ ext q a' b', c ∈ f)
    (init : Valuation)
    (consistent : ∀ l ∈ conds ++ [(p,false),(q,true)], init l.1 = !l.2) :
    ∃ g, ∃ t : Trace f g, conds ++ [(p,false),(q,true)] ∈ g ∧
      t.cost + 2 ≤ (3*(conds.length+3)+3)*16 := by
  have ea : GuardedLitImp f conds a a' := by
    obtain ⟨a,s⟩ := a
    obtain ⟨a',s'⟩ := a'
    change s = s' at asign
    subst s'
    exact GuardedLitImp.fromWire ca s
  have eb : GuardedLitImp f conds b b' := by
    obtain ⟨b,s⟩ := b
    obtain ⟨b',s'⟩ := b'
    change s = s' at bsign
    subst s'
    exact GuardedLitImp.fromWire cb s
  exact guardedAndSignedForward conds p q a b a' b' ea eb lGate rGate init consistent

/-- Reorder the two final literals while retaining the exact guard
    prefix. This changes only the clause orientation used by resolution. -/
theorem guardedEqSymm (conds : Clause) (a b : Nat) (h : GuardedWireEq f conds a b) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds b a ∧ t.cost ≤ 2 := by
  obtain ⟨g,t,eq,bound⟩ := (GuardedLitEq.fromWire h).symm
  exact ⟨g,t,eq.toWire,bound⟩

theorem GuardedWireEq.keep (h : GuardedWireEq f conds a b) (t : Trace f g) :
    GuardedWireEq g conds a b :=
  h.imp_right (fun h bit => t.keep _ (h bit))

/-- Both directions for two concrete gate outputs. Same-sign wiring and
    prior conditional input equalities are all that is copied at each
    gate. A guard can mention shared source wires, but not these new IDs. -/
theorem guardedAndCongruence (conds : Clause) (p q : Nat) (a b a' b' : Lit)
    (asign : a.2 = a'.2) (bsign : b.2 = b'.2)
    (ca : GuardedWireEq f conds a.1 a'.1) (cb : GuardedWireEq f conds b.1 b'.1)
    (lGate : ∀ c ∈ ext p a b, c ∈ f) (rGate : ∀ c ∈ ext q a' b', c ∈ f)
    (distinct : p ≠ q)
    (fresh : ∀ l ∈ conds, l.1 ≠ p ∧ l.1 ≠ q)
    (v : Valuation) (fixed : ∀ l ∈ conds, v l.1 = !l.2) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds p q ∧
      t.cost ≤ 2*((3*(conds.length+3)+3)*16)+1 := by
  have ea : GuardedLitEq f conds a a' := by
    obtain ⟨a,s⟩ := a
    obtain ⟨a',s'⟩ := a'
    change s = s' at asign
    subst s'
    simpa [Lit.phase] using (GuardedLitEq.fromWire ca).polar s
  have eb : GuardedLitEq f conds b b' := by
    obtain ⟨b,s⟩ := b
    obtain ⟨b',s'⟩ := b'
    change s = s' at bsign
    subst s'
    simpa [Lit.phase] using (GuardedLitEq.fromWire cb).polar s
  exact guardedAndSignedCongruence conds p q a b a' b' ea eb lGate rGate distinct fresh v fixed

/-- A typed gate template is realized by known clauses on concrete IDs.
    There is no allocation or semantic equivalence assumed by this predicate. -/
def Circuit.Realized (p : Circuit n k) (f : Cnf) (ids : Nat -> Nat) : Prop :=
  match p with
  | .stop => True
  | @Circuit.gate j _ a b _ _ rest =>
    (∀ c ∈ ext (ids j) (ids a.1,a.2) (ids b.1,b.2), c ∈ f) ∧ rest.Realized f ids

theorem Circuit.Realized.mono {p : Circuit n k} {ids : Nat -> Nat}
    (h : p.Realized f ids) (inc : ∀ c ∈ f, c ∈ g) : p.Realized g ids := by
  induction p with
  | stop => trivial
  | gate _ _ _ _ rest ih =>
    exact ⟨fun c hc => inc _ (h.1 c hc),ih h.2⟩

theorem Circuit.Realized.keep (p : Circuit n k) (ids : Nat -> Nat)
    (h : p.Realized f ids) (t : Trace f g) : p.Realized g ids :=
  Circuit.Realized.mono h t.keep

theorem Circuit.realizedOutput (p : Circuit n k) (f : Cnf) :
    p.Realized (p.output f) id := by
  induction p generalizing f with
  | stop => trivial
  | @gate j k a b ha hb rest ih =>
    change (∀ c ∈ ext j a b, c ∈ rest.output (ext j a b ++ f)) ∧
      rest.Realized (rest.output (ext j a b ++ f)) id
    exact ⟨fun c hc => rest.keep _ _ (List.mem_append.mpr (Or.inl hc)),ih _⟩

/-- Wire maps agreeing on all valid template IDs describe the same
    clauses, regardless of their default outside the circuit arena. -/
theorem Circuit.Realized.mapCongr {p : Circuit n k} {l r : Nat -> Nat}
    (h : p.Realized f l) (agree : ∀ i, i < k -> l i = r i) : p.Realized f r := by
  induction p with
  | stop => trivial
  | @gate n k a b ha hb rest ih =>
    have le : n+1 ≤ k := by
      suffices ∀ a b, Circuit a b -> a ≤ b from this _ _ rest
      intro a b p
      induction p with
      | stop => omega
      | gate _ _ _ _ _ ih => omega
    refine ⟨?_,ih h.2 agree⟩
    intro c hc
    apply h.1
    rw [agree n (by omega),agree a.1 (by omega),agree b.1 (by omega)]
    exact hc

/-- Transport the equality of two already-built gate networks. This
    variant emits no duplicate gates and works on the actual count and
    comparator wires already present in the proof arena. -/
theorem Circuit.existingCongruence (p : Circuit n k) (l r : Nat -> Nat) (conds : Clause)
    (hasL : p.Realized f l) (hasR : p.Realized f r)
    (fresh : ∀ j, n ≤ j -> j < k ->
      ∀ c ∈ conds, c.1 ≠ l j ∧ c.1 ≠ r j)
    (v : Valuation) (fixed : ∀ c ∈ conds, v c.1 = !c.2)
    (inputs : ∀ j, j < n -> GuardedWireEq f conds (l j) (r j)) :
    ∃ g, ∃ t : Trace f g, (∀ j, j < k -> GuardedWireEq g conds (l j) (r j)) ∧
      t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*(k-n) := by
  induction p generalizing f with
  | stop => exact ⟨f,.nil,inputs,by simp [Trace.cost]⟩
  | @gate n k a b ha hb rest ih =>
    let budget := 2*((3*(conds.length+3)+3)*16)+1
    have order : n+1 ≤ k := by
      suffices ∀ i j, Circuit i j -> i ≤ j from this _ _ rest
      intro i j q
      induction q with
      | stop => omega
      | gate _ _ _ _ _ ih => omega
    have s : ∃ g, ∃ t : Trace f g, GuardedWireEq g conds (l n) (r n) ∧ t.cost ≤ budget := by
      by_cases eq : l n = r n
      · exact ⟨f,.nil,Or.inl eq,Nat.zero_le _⟩
      · exact guardedAndCongruence conds (l n) (r n)
          (l a.1,a.2) (l b.1,b.2) (r a.1,a.2) (r b.1,b.2) rfl rfl
          (inputs _ ha) (inputs _ hb) hasL.1 hasR.1 eq
          (fresh n (Nat.le_refl _) (by omega)) v fixed
    obtain ⟨middle,t,now,cost⟩ := s
    have start (j : Nat) (hj : j < n+1) : GuardedWireEq middle conds (l j) (r j) := by
      by_cases h : j < n
      · exact (inputs j h).keep t
      · have eq : j = n := by omega
        simpa [eq] using now
    obtain ⟨g,u,all,sz⟩ := ih (Circuit.Realized.keep rest l hasL.2 t) (Circuit.Realized.keep rest r hasR.2 t)
      (fun j hj hk => fresh j (by omega) hk) start
    refine ⟨g,t.thenDo u,all,?_⟩
    rw [Trace.costThen,show k-n = (k-(n+1))+1 by omega,Nat.mul_add,Nat.mul_one]
    change t.cost ≤ 2 * ((3 * (conds.length+3)+3) * 16) + 1 at cost
    omega

/-- Output IDs are positive; only external inputs may carry a polarity.
    Operand clauses refer to their physical literals, not an extra gate. -/
def Circuit.SignedRealized (p : Circuit n k) (f : Cnf) (ids : Nat → Lit) : Prop :=
  match p with
  | .stop => True
  | @Circuit.gate j _ a b _ _ rest =>
    (ids j).2 = true ∧
    (∀ c ∈ ext (ids j).1 ((ids a.1).phase a.2) ((ids b.1).phase b.2), c ∈ f) ∧
    rest.SignedRealized f ids

theorem Circuit.SignedRealized.mono {p : Circuit n k} {ids : Nat → Lit}
    (h : p.SignedRealized f ids) (inc : ∀ c ∈ f, c ∈ g) : p.SignedRealized g ids := by
  induction p with
  | stop => trivial
  | gate _ _ _ _ _ ih => exact ⟨h.1,fun c hc => inc _ (h.2.1 c hc),ih h.2.2⟩

theorem Circuit.signedCongruence (p : Circuit n k) (l r : Nat → Lit) (conds : Clause)
    (left : p.SignedRealized f l) (right : p.SignedRealized f r)
    (safe : ∀ j, n ≤ j → j < k → (l j).1 ≠ (r j).1 ∧
      ∀ d ∈ conds, d.1 ≠ (l j).1 ∧ d.1 ≠ (r j).1)
    (v : Valuation) (known : ∀ d ∈ conds, v d.1 = !d.2)
    (input : ∀ j, j < n → GuardedLitEq f conds (l j) (r j)) :
    ∃ g, ∃ t : Trace f g, (∀ j, j < k → GuardedLitEq g conds (l j) (r j)) ∧
      t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*(k-n) := by
  induction p generalizing f with
  | stop => exact ⟨f,.nil,input,by simp [Trace.cost]⟩
  | @gate n k a b ha hb rest ih =>
    have grow : n+1 ≤ k := by
      suffices ∀ x y, Circuit x y → x ≤ y from this _ _ rest
      intro x y p
      induction p with
      | stop => omega
      | gate _ _ _ _ _ ih => omega
    have h := safe n (Nat.le_refl _) (by omega)
    obtain ⟨mid,t,out,tc⟩ := guardedAndSignedCongruence conds (l n).1 (r n).1
      ((l a.1).phase a.2) ((l b.1).phase b.2) ((r a.1).phase a.2) ((r b.1).phase b.2)
      ((input _ ha).polar _) ((input _ hb).polar _) left.2.1 right.2.1 h.1 h.2 v known
    have pinned : GuardedLitEq mid conds (l n) (r n) := by
      have lpos : l n = ((l n).1,true) := Prod.ext rfl left.1
      have rpos : r n = ((r n).1,true) := Prod.ext rfl right.1
      rw [lpos,rpos]
      exact GuardedLitEq.fromWire out
    obtain ⟨g,u,all,uc⟩ := ih (left.2.2.mono t.keep) (right.2.2.mono t.keep)
      (fun j low high => safe j (by omega) high) (by
        intro j hj
        by_cases e : j = n
        · subst j; exact pinned
        · exact (input j (by omega)).keep t)
    refine ⟨g,t.thenDo u,all,?_⟩
    rw [Trace.costThen,show k-n = (k-(n+1))+1 by omega,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_comm t.cost]
    exact Nat.add_le_add uc tc

end HittingXor.ER
