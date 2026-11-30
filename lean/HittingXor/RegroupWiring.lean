import HittingXor.RegroupGates
import HittingXor.WordCongruence

namespace HittingXor.ER

/-- Enumerate just the definitional clauses, without exporting unrelated
    premises. The numeric map can alias existing input wires. -/
def Circuit.definitionRows (p : Circuit n k) (w : Nat → Nat) : Cnf :=
  match p with
  | .stop => []
  | @Circuit.gate j _ a b _ _ q =>
    ext (w j) (w a.1,a.2) (w b.1,b.2) ++ q.definitionRows w

theorem Circuit.realizedIffRows (p : Circuit n k) (w : Nat → Nat) (f : Cnf) :
    p.Realized f w ↔ ∀ c ∈ p.definitionRows w, c ∈ f := by
  induction p with
  | stop => simp [Circuit.definitionRows,Circuit.Realized]
  | @gate j k a b ha hb q ih =>
    rw [Circuit.Realized,ih,Circuit.definitionRows]
    constructor
    · rintro ⟨front,tail⟩ c hc
      exact (List.mem_append.mp hc).elim (front c) (tail c)
    · intro h
      exact ⟨fun c hc => h c (List.mem_append.mpr (.inl hc)),
        fun c hc => h c (List.mem_append.mpr (.inr hc))⟩

theorem Circuit.definitionRowsRename (p : Circuit n k) (l r : Nat → Nat) :
    p.definitionRows (r ∘ l) =
      (p.definitionRows l).map (fun c => c.map (fun j => (r j.1,j.2))) := by
  induction p with
  | stop => rfl
  | @gate j k a b ha hb q ih =>
    simp [Circuit.definitionRows,ih,ext,flip,List.map_append,Function.comp_apply]

/-- Six ordinary positive-output full adders really occur as subcircuits
    of a regrouping column. Slot lookup is wiring only, never semantic
    equivalence to a second or unrelated circuit. -/
def regroupAdderWire (slot : Fin 6) (j : Nat) : Nat :=
  if j = 0 then [8,10,21,8,9,54][slot.val]'(by simp)
  else if j = 1 then [9,11,32,10,11,65][slot.val]'(by simp)
  else if j = 2 then slot.val else 12+11*slot.val+(j-3)

private theorem slotCases (slot : Fin 6) :
    slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 ∨ slot = 4 ∨ slot = 5 := by
  have h : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨ slot.val = 4 ∨ slot.val = 5 := by
    have := slot.isLt
    omega
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

private theorem checkedSlots (slot : Fin 6) :
    (posAdder.definitionRows (regroupAdderWire slot)).all
      (fun c => (regroupColumn.definitionRows id).contains c) = true := by
  rcases slotCases slot with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem regroupRealizedAdders (f : Cnf) (ids : Nat → Nat) (slot : Fin 6)
    (defs : regroupColumn.Realized f ids) :
    posAdder.Realized f (ids ∘ regroupAdderWire slot) := by
  apply (posAdder.realizedIffRows _ _).mpr
  intro c hc
  rw [Circuit.definitionRowsRename] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have raw : d ∈ regroupColumn.definitionRows id := by
    have h := (List.all_eq_true.mp (checkedSlots slot)) _ hd
    simpa using h
  have all := (regroupColumn.realizedIffRows ids f).mp defs
  apply all
  rw [show ids = ids ∘ id by rfl,Circuit.definitionRowsRename]
  exact List.mem_map.mpr ⟨d,raw,rfl⟩

theorem regroupColumnRealizesAdders (w : Wiring 12 base) (f : Cnf) (slot : Fin 6) :
    let q := regroupColumn.instantiate w
    posAdder.Realized (q.circuit.output f) (q.ids ∘ regroupAdderWire slot) :=
  regroupRealizedAdders _ _ slot (regroupColumn.instantiateRealized w f)

/-- Exact physical definition clauses of a little-endian binary ripple,
    independent of whether its columns are sequential or interleaved. -/
inductive RealizedRipple (f : Cnf) : Nat → List (Nat × Nat) → List Nat → Nat → Prop
  | nil {carry} : RealizedRipple f carry [] [] carry
  | cons {carry a b tail outputs last} (ids : Nat → Nat) :
      posAdder.Realized f ids →
      ids 0 = a → ids 1 = b → ids 2 = carry →
      RealizedRipple f (ids 13) tail outputs last →
      RealizedRipple f carry ((a,b)::tail) (ids 12::outputs) last

theorem RealizedRipple.mono (d : RealizedRipple f carry inputs outputs last)
    (inc : ∀ c ∈ f, c ∈ g) : RealizedRipple g carry inputs outputs last := by
  induction d with
  | nil => exact .nil
  | cons ids facts a b c rest ih => exact .cons ids (facts.mono inc) a b c ih

private def slotCarry (i : Fin 6) : Fin 8 := ⟨i.val,by have := i.isLt; omega⟩

def regroupOperands (raw : List (Fin 4 → Nat)) (sums : Fin 6 → List Nat) (slot : Fin 6) :
    List (Nat × Nat) :=
  if slot = 0 then raw.map (fun x => (x 0,x 1))
  else if slot = 1 then raw.map (fun x => (x 2,x 3))
  else if slot = 2 then (sums 0).zip (sums 1)
  else if slot = 3 then raw.map (fun x => (x 0,x 2))
  else if slot = 4 then raw.map (fun x => (x 1,x 3))
  else (sums 3).zip (sums 4)

/-- The interleaved run decomposes into six exact ripple proofs with
    intermediate sums wired into the third and sixth lanes. No new
    gates and no semantic comparison between unrelated words. -/
theorem regroupAsRipples (d : RegroupFrames f prior raw pairs) :
    ∃ sums : Fin 6 → List Nat, ∃ carries : Fin 6 → Nat,
      (∀ i, RealizedRipple f (prior (slotCarry i)) (regroupOperands raw sums i)
        (sums i) (carries i)) ∧ pairs = (sums 2).zip (sums 5) := by
  induction d with
  | @nil prior =>
    exact ⟨fun _ => [],fun i => prior (slotCarry i),fun i => by
      rcases slotCases i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .nil,rfl⟩
  | @cons prior row rest pairs ids defs seed data _ ih =>
    obtain ⟨tail,carry,traces,out⟩ := ih
    let sums (i : Fin 6) := ids (regroupAdderWire i 12) :: tail i
    have row0 : ids 8 = row 0 := data 0
    have row1 : ids 9 = row 1 := data 1
    have row2 : ids 10 = row 2 := data 2
    have row3 : ids 11 = row 3 := data 3
    have ops (i : Fin 6) : regroupOperands (row::rest) sums i =
        (ids (regroupAdderWire i 0),ids (regroupAdderWire i 1)) :: regroupOperands rest tail i := by
      rcases slotCases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [regroupOperands,sums,regroupAdderWire,row0,row1,row2,row3,List.zip_cons_cons]
      all_goals first | exact ⟨row0.symm,row2.symm⟩ | exact ⟨row1.symm,row3.symm⟩ | exact ⟨rfl,rfl⟩
    have switch (i : Fin 6) : regroupAdderWire i 13 = (regroupOutput (slotCarry i)).val := by
      rcases slotCases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨sums,carry,?_,?_⟩
    · intro i
      rw [ops]
      exact .cons (ids ∘ regroupAdderWire i) (regroupRealizedAdders _ _ i defs)
        rfl rfl (by simpa [regroupAdderWire,slotCarry] using seed (slotCarry i))
        (by simpa [Function.comp_def,switch i] using traces i)
    · change (ids (regroupOutput 6).val,ids (regroupOutput 7).val)::pairs =
        (ids (regroupAdderWire 2 12),ids (regroupAdderWire 5 12))::(tail 2).zip (tail 5)
      rw [out]
      rfl

/-- The ordinary count accumulator uses precisely the same realized
    ripple interface as each of the six interleaved regroup lanes. -/
theorem buildWordRealizedRipple (xs : List (Fin base × Fin base)) (carry : Fin base) (f : Cnf) :
    let p := buildWord xs carry
    RealizedRipple (p.circuit.output f) carry.val (xs.map fun x => (x.1.val,x.2.val))
      (p.sum.map Fin.val) p.carry.val := by
  cases xs with
  | nil => rw [buildWord]; exact .nil
  | cons x rest =>
    obtain ⟨a,b⟩ := x
    rw [buildWord]
    dsimp only
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have up : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := rest.map (fun x => (wordUp up x.1,wordUp up x.2))
    let p := buildWord ys (q.outputWires 13)
    let g := p.circuit.output (q.circuit.output f)
    have eq : (q.circuit.thenDo p.circuit).output f = g := q.circuit.outputThen _ _
    let tr := buildWordRealizedRipple ys (q.outputWires 13) (q.circuit.output f)
    have gate : posAdder.Realized g q.ids :=
      (posAdder.instantiateRealized w f).mono (p.circuit.keep _)
    have a0 : q.ids 0 = a.val :=
      posAdder.instantiateOldOutput w 0 (by decide)
    have b1 : q.ids 1 = b.val :=
      posAdder.instantiateOldOutput w 1 (by decide)
    have c2 : q.ids 2 = carry.val :=
      posAdder.instantiateOldOutput w 2 (by decide)
    have more : RealizedRipple g (q.ids 13) (rest.map fun x => (x.1.val,x.2.val))
        (p.sum.map Fin.val) p.carry.val := by
      simpa [ys,List.map_map,Function.comp_def,wordUp,Instance.ids,p] using tr
    rw [eq]
    exact .cons q.ids gate a0 b1 c2 more
termination_by xs.length
decreasing_by simp_wf <;> simp_all [ys]

/-- Two realized ripples compare without allocating either network.
    Only the supplied aligned operand facts and one initial carry fact
    are needed; the recursive proof follows the physical carry chain. -/
theorem RealizedRipple.congruence
    (p : RealizedRipple f a xs outA lastA) (q : RealizedRipple f b ys outB lastB)
    (seed : GuardedWireEq f [] a b)
    (same : AlignedWires (fun (x y : Nat × Nat) =>
      GuardedWireEq f [] x.1 y.1 ∧ GuardedWireEq f [] x.2 y.2) xs ys) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) outA outB ∧ GuardedWireEq g [] lastA lastB ∧
      t.cost ≤ 4235*xs.length := by
  cases same with
  | nil =>
    cases p; cases q
    exact ⟨f,.nil,.nil,seed,by simp [Trace.cost]⟩
  | @cons x y tailX tailY agree rest =>
    obtain ⟨x0,x1⟩ := x
    obtain ⟨y0,y1⟩ := y
    cases p with
    | cons left hasL lx0 lx1 lc0 lp =>
      cases q with
      | cons right hasR ry0 ry1 rc0 rp =>
        have incid (j : Nat) (hj : j < 3) : GuardedWireEq f [] (left j) (right j) := by
          have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases h with rfl | rfl | rfl
          · rw [lx0,ry0]; exact agree.1
          · rw [lx1,ry1]; exact agree.2
          · rw [lc0,rc0]; exact seed
        obtain ⟨mid,t,after,tc⟩ := posAdder.existingCongruence left right [] hasL hasR
          (by simp) (fun _ => false) (by simp) incid
        obtain ⟨g,u,all,last,uc⟩ := RealizedRipple.congruence (lp.mono t.keep) (rp.mono t.keep)
          (after 13 (by decide))
          (rest.mono (fun _ _ h => ⟨h.1.keep t,h.2.keep t⟩))
        refine ⟨g,t.thenDo u,.cons ((after 12 (by decide)).keep u) all,last,?_⟩
        rw [Trace.costThen]
        change t.cost ≤ 4235 at tc
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
termination_by xs.length
decreasing_by simp_wf <;> simp_all

end HittingXor.ER
