import HittingXor.StateClauses

namespace HittingXor.ER

/-- Conditional equality of existing wire IDs. The list contains the
    negations of the guards, as they appear in the emitted clauses. -/
def GuardedWireEq (f : Cnf) (conds : Clause) (a b : Nat) : Prop :=
  a = b ∨ ∀ bit : Bool, conds ++ [(a,!bit),(b,bit)] ∈ f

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
  let goal : Clause := conds ++ [(p,false),(q,true)]
  let xs := [a.1,b.1,a'.1,b'.1]
  have scopeCond (l : Lit) (hl : l ∈ conds) : l.1 ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l,List.mem_append.mpr (Or.inl hl),rfl⟩))
  have scopeP : p ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(p,false),by simp [goal],rfl⟩))
  have scopeQ : q ∈ xs ++ goal.map Prod.fst :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(q,true),by simp [goal],rfl⟩))
  obtain ⟨g,t,hm,cost⟩ := emitPinnedClause (f := f) (c := goal) (w := conds.length+3)
    xs init consistent (by
      intro v bad
      have hp : v p = true := bad (p,false) (by simp [goal])
      have hq : v q = false := bad (q,true) (by simp [goal])
      have hcond (l : Lit) (hl : l ∈ conds) : v l.1 = !l.2 :=
        bad l (List.mem_append.mpr (Or.inl hl))
      have contrary {x y : Bool} (h : x ≠ y) : x = !y := by
        cases x <;> cases y <;> simp_all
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
            · rcases cb with same | h
              · exact False.elim (hrb (by rwa [← same,← bsign]))
              · refine ⟨conds ++ [(b.1,!b.2),(b'.1,b.2)],h _,by simp,?_⟩
                intro l hl
                rcases List.mem_append.mp hl with hl | hl
                · exact ⟨scopeCond l hl,hcond l hl⟩
                · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
                  rcases hl with rfl | rfl
                  · exact ⟨by simp [xs],by simpa using hb⟩
                  · exact ⟨by simp [xs],by simpa [bsign] using contrary hrb⟩
          · rcases ca with same | h
            · exact False.elim (hra (by rwa [← same,← asign]))
            · refine ⟨conds ++ [(a.1,!a.2),(a'.1,a.2)],h _,by simp,?_⟩
              intro l hl
              rcases List.mem_append.mp hl with hl | hl
              · exact ⟨scopeCond l hl,hcond l hl⟩
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
                rcases hl with rfl | rfl
                · exact ⟨by simp [xs],by simpa using ha⟩
                · exact ⟨by simp [xs],by simpa [asign] using contrary hra⟩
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
        · exact ⟨by simp [xs],contrary ha⟩)
  exact ⟨g,t,hm,cost⟩

/-- Reorder the two final literals while retaining the exact guard
    prefix. This changes only the clause orientation used by resolution. -/
theorem guardedEqSymm (conds : Clause) (a b : Nat) (h : GuardedWireEq f conds a b) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds b a ∧ t.cost ≤ 2 := by
  cases h with
  | inl eq => exact ⟨f,.nil,Or.inl eq.symm,Nat.zero_le _⟩
  | inr clauses =>
    let target (bit : Bool) := conds ++ [(b,!bit),(a,bit)]
    have single (bit : Bool) :
        ∃ g, ∃ t : Trace f g, target bit ∈ g ∧ t.cost ≤ 1 := by
      have sub : ∀ l ∈ conds ++ [(a,!(!bit)),(b,!bit)], l ∈ target bit := by
        intro l h
        simp only [target,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Bool.not_not] at h ⊢
        exact h.imp_right Or.symm
      exact ⟨_,.weak (clauses (!bit)) sub .nil,List.mem_cons_self ..,Nat.le_refl _⟩
    obtain ⟨g,t,hn,sz⟩ := deriveBatch f [target false,target true] 1 (by
      intro c h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact single false
      · exact single true)
    refine ⟨g,t,Or.inr ?_,?_⟩
    · intro bit
      cases bit <;> exact hn _ (by simp [target])
    · simpa using sz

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
  obtain ⟨g,t,forward,szF⟩ := guardedAndForward conds p q a b a' b' asign bsign ca cb lGate rGate vF hF
  obtain ⟨g1,r1,caR,sz1⟩ := guardedEqSymm conds a.1 a'.1 (ca.keep t)
  obtain ⟨g2,r2,cbR,sz2⟩ := guardedEqSymm conds b.1 b'.1 ((cb.keep t).keep r1)
  let sofar := t.thenDo (r1.thenDo r2)
  obtain ⟨g3,z,reverse,szR⟩ := guardedAndForward conds q p a' b' a b asign.symm bsign.symm
    (caR.keep r2) cbR (fun c hc => sofar.keep _ (rGate c hc))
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

end HittingXor.ER
