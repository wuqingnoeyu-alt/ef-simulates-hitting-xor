import HittingXor.AffineWitness
import HittingXor.SymbolicProjection
import HittingXor.GateLocal
import HittingXor.SharedDescent

namespace HittingXor

open Affine

private def parityRow : Equation := ⟨[true,true],false⟩

example : count 2 [parityRow] = 2 := by decide
example : count 2 [parityRow,⟨[true,true],true⟩] = 0 := by decide
example : symbolicVolume [parityRow] 1 [false] = 1 := by decide
example : symbolicVolume [parityRow] 1 [true] = 1 := by decide
example :
    ∃ s : List Bool, s.length = 2 ∧
      ∀ x : List Bool, x.length = 2 →
        combination [parityRow,⟨[true,true],true⟩] s x = true := by
  exact inconsistencyWitness 2 [parityRow, ⟨[true,true],true⟩] (by decide)

private def u : ER.Lit := (0,true)
private def negU : ER.Lit := (0,false)
private def f : ER.Cnf := [[u],[negU]]
private def forceU : ER.Reason f [] [] [u] := ⟨[],by decide,by simp⟩
private def contradiction : ER.Reason f [] [u] [] :=
  ⟨[negU],by decide,by
    intro l hm
    simp only [List.mem_singleton] at hm
    subst l
    exact Or.inr (by decide)⟩

example : ∃ r : ER.Refutation f, r.steps ≤ 5 := by
  exact ER.rupEmpty (.push .empty forceU) contradiction

end HittingXor
