import HittingXor.StateClauses
import HittingXor.CircuitWiring

namespace HittingXor.ER

/-- For a pivoted projected flat, the old mask matches exactly one
    child. The first two gates are the two switched terms; their joined
    indicator uses these same wires. -/
def splitMaskColumn : Circuit 2 6 :=
  .gate (0,true) (1,false) (by decide) (by decide) <|
  .gate (0,true) (1,true) (by decide) (by decide) <|
  .gate (2,false) (3,false) (by decide) (by decide) <|
  .gate (4,false) (4,false) (by decide) (by decide) .stop

theorem splitMaskBits (v : Valuation) :
    splitMaskColumn.evaluate v 2 = (v 0 && !v 1) ∧
    splitMaskColumn.evaluate v 3 = (v 0 && v 1) ∧
    splitMaskColumn.evaluate v 5 = v 0 := by
  cases h : v 0 <;> cases k : v 1 <;>
    simp [splitMaskColumn,Circuit.evaluate,evaluateAnd,signedValue,h,k]

/-- Both indicators cannot be true and the joined indicator agrees with
    the parent on each branch. Splits are local, not over prefix bits. -/
theorem splitMaskTrace (w : Wiring 2 base) :
    let q := splitMaskColumn.instantiate w
    let lo := (q.outputWires 2).val
    let hi := (q.outputWires 3).val
    let joined := (q.outputWires 5).val
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [(lo,false),(hi,false)] ∈ g ∧
      [((w 0).val,false),(joined,true)] ∈ g ∧
      [((w 0).val,true),(joined,false)] ∈ g ∧ t.cost ≤ 314 := by
  dsimp only
  let q := splitMaskColumn.instantiate w
  let lo := (q.outputWires 2).val
  let hi := (q.outputWires 3).val
  let joined := (q.outputWires 5).val
  have gap : q.finish - base = 4 := by
    have s := splitMaskColumn.instantiateSize w
    change q.finish + 2 = base + 6 at s
    omega
  have evaluation (v : Valuation) :
      q.circuit.evaluate v lo = (v (w 0).val && !v (w 1).val) ∧
      q.circuit.evaluate v hi = (v (w 0).val && v (w 1).val) ∧
      q.circuit.evaluate v joined = v (w 0).val := by
    let sample : Valuation := fun j => if j = 0 then v (w 0).val else v (w 1).val
    have agree : Agree w sample v := by
      intro j
      have h : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
      rcases h with h | h
      · have eq : j = 0 := Fin.ext h
        subst j
        rfl
      · have eq : j = 1 := Fin.ext h
        subst j
        rfl
    have ev := splitMaskColumn.instantiateEvaluate w agree
    have h := splitMaskBits sample
    exact ⟨(ev 2).symm.trans h.1,(ev 3).symm.trans h.2.1,(ev 5).symm.trans h.2.2⟩
  let bits := [(w 0).val,(w 1).val]
  have bound (i : Nat) (h : i ∈ bits) : i < base := by
    simp only [bits,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (w 0).isLt
    · exact (w 1).isLt
  have transfer : KnownTransfer w (fun _ => true) (fun j => bits.contains j) := by
    intro i _
    have h : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases h with h | h
    · have eq : i = 0 := Fin.ext h
      subst i
      simp [bits]
    · have eq : i = 1 := Fin.ext h
      subst i
      simp [bits]
  obtain ⟨g,t,separate,sz⟩ := q.circuit.emitLocal (f := f) (c := [(lo,false),(hi,false)]) bits bound (by
    intro v
    have ⟨hL,hR,_⟩ := evaluation v
    cases e : v (w 1).val
    · refine ⟨hi,splitMaskColumn.instantiateFreshOutput w 3 (by decide),
        splitMaskColumn.instantiateAvailable w transfer 3 (by decide),?_⟩
      simp [hR,e]
    · refine ⟨lo,splitMaskColumn.instantiateFreshOutput w 2 (by decide),
        splitMaskColumn.instantiateAvailable w transfer 2 (by decide),?_⟩
      simp [hL,e])
  have joinedProof (b : Bool) :
      ∃ a, ∃ u : Trace (q.circuit.output f) a,
        [((w 0).val,!b),(joined,b)] ∈ a ∧ u.cost ≤ 78 := by
    let k : Nat -> Bool := fun j => (j == (w 0).val) || [(w 1).val].contains j
    have tr : KnownTransfer w (fun _ => true) k := by
      intro i _
      have h : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases h with h | h
      · have eq : i = 0 := Fin.ext h
        subst i
        simp [k]
      · have eq : i = 1 := Fin.ext h
        subst i
        simp [k]
    obtain ⟨a,u,hm,hu⟩ := q.circuit.emitLocalPinned (f := f)
      (c := [((w 0).val,!b),(joined,b)]) (w := 0) [(w 1).val]
      (by intro j hj; rw [List.mem_singleton.mp hj]; exact (w 1).isLt)
      (w 0) b (List.mem_cons_self ..) (by
        intro v hv
        refine Or.inl ⟨joined,splitMaskColumn.instantiateFreshOutput w 5 (by decide),
          splitMaskColumn.instantiateAvailable w tr 5 (by decide),?_⟩
        rw [(evaluation v).2.2,hv]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [gap] at hu
    change u.cost+2 ≤ 80 at hu
    exact ⟨a,u,hm,by omega⟩
  obtain ⟨_,one,left,priceL⟩ := joinedProof true
  obtain ⟨_,two,right,priceR⟩ := joinedProof false
  obtain ⟨a,t₁,inc,price₁⟩ := one.rebase g t.keep
  obtain ⟨b,t₂,inb,price₂⟩ := two.rebase a (fun c h => t₁.keep _ (t.keep _ h))
  refine ⟨b,t.thenDo (t₁.thenDo t₂),t₂.keep _ (t₁.keep _ separate),t₂.keep _ (inc _ left),
    inb _ right,?_⟩
  rw [Trace.costThen,Trace.costThen,price₁,price₂]
  rw [gap] at sz
  change t.cost+2 ≤ 160 at sz
  omega

end HittingXor.ER
