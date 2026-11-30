import HittingXor.CircuitCut
import HittingXor.Words

namespace HittingXor.ER

/-- One ripple column in the same AND/inversion basis as the ER kernel.
    Inputs 0,1 are the addends, 2 is the carry. Output wires 8 and 11
    are complemented, so their positive literals denote zero bits. -/
def fullAdder : Circuit 3 12 :=
  .gate (0,true) (1,false) (by decide) (by decide) <|
  .gate (0,false) (1,true) (by decide) (by decide) <|
  .gate (3,false) (4,false) (by decide) (by decide) <|
  .gate (5,false) (2,false) (by decide) (by decide) <|
  .gate (5,true) (2,true) (by decide) (by decide) <|
  .gate (6,false) (7,false) (by decide) (by decide) <|
  .gate (0,true) (1,true) (by decide) (by decide) <|
  .gate (5,false) (2,true) (by decide) (by decide) <|
  .gate (9,false) (10,false) (by decide) (by decide) .stop

theorem fullAdderBits (v : Valuation) :
    (!(fullAdder.evaluate v 8)) = xor (xor (v 0) (v 1)) (v 2) ∧
    (!(fullAdder.evaluate v 11)) = ((v 0 && v 1) || (xor (v 0) (v 1) && v 2)) := by
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
    simp [fullAdder,Circuit.evaluate,evaluateAnd,signedValue,h0,h1,h2]

/-- Emit one implicate of a column truth table given its concrete three input
    bits. The antecedent is placed in the clause (not added to the formula).
    The trace is reused directly by consumers of the derived clause. -/
theorem fullAdderRow (a b carry : Bool) (i : Nat) (hi : i = 8 ∨ i = 11) :
    let v : Valuation := fun j => if j = 0 then a else if j = 1 then b else carry
    let c : Clause := [(0,!a),(1,!b),(2,!carry),(i,fullAdder.evaluate v i)]
    ∃ g, ∃ t : Trace (fullAdder.output f) g, c ∈ g ∧ t.cost ≤ 73 := by
  dsimp only
  let v : Valuation := fun j => if j = 0 then a else if j = 1 then b else carry
  let c : Clause := [(0,!a),(1,!b),(2,!carry),(i,fullAdder.evaluate v i)]
  change ∃ g, ∃ t : Trace (fullAdder.output f) g, c ∈ g ∧ t.cost ≤ 73
  let known : Nat -> Bool := fun j => j < 3
  have hf (j : Nat) (h : known j = true) : flip (j,v j) ∈ c := by
    have hn : j < 3 := by simpa [known] using h
    have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcase with rfl | rfl | rfl <;> simp [c,flip,v]
  have ok : fullAdder.available known i = true := by
    rcases hi with rfl | rfl <;> decide
  obtain ⟨cut,hcut⟩ := Circuit.conflictLeaf (c := c) (f := f) (d := 0)
    fullAdder v known hf (fun j h => by simpa [known] using h)
    (by omega) ok (by simp [c])
  obtain ⟨g,t,hm,hb⟩ := cut.build 0 73 hcut
  exact ⟨g,t,hm,by omega⟩

end HittingXor.ER
