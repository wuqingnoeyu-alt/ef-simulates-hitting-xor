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

theorem regroupColumnRealizesAdders (w : Wiring 12 base) (f : Cnf) (slot : Fin 6) :
    let q := regroupColumn.instantiate w
    posAdder.Realized (q.circuit.output f) (q.ids ∘ regroupAdderWire slot) := by
  dsimp only
  let q := regroupColumn.instantiate w
  apply (posAdder.realizedIffRows _ _).mpr
  intro c hc
  rw [Circuit.definitionRowsRename] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have raw : d ∈ regroupColumn.definitionRows id := by
    have h := (List.all_eq_true.mp (checkedSlots slot)) _ hd
    simpa using h
  have all := (regroupColumn.realizedIffRows q.ids (q.circuit.output f)).mp
    (regroupColumn.instantiateRealized w f)
  apply all
  rw [show q.ids = q.ids ∘ id by rfl,Circuit.definitionRowsRename]
  exact List.mem_map.mpr ⟨d,raw,rfl⟩

end HittingXor.ER
