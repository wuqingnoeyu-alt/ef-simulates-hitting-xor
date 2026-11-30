import Std.Tactic

namespace HittingXor

def digit (b : Bool) : Nat := if b then 1 else 0

def addBit (a b c : Bool) : Bool × Bool :=
  let x := a != b
  (x != c, (a && b) || (x && c))

theorem columnCorrect (a b c : Bool) :
    digit (addBit a b c).1 + 2 * digit (addBit a b c).2 =
      digit a + digit b + digit c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A local-state invariant holds after arbitrarily many columns.
    The hypothesis is a proof of the fixed transition relation, not a new axiom. -/
theorem invariantFold {State Input : Type} (step : State → Input → State)
    (I : State → Prop) (closed : ∀ s x, I s → I (step s x))
    (xs : List Input) (s : State) (base : I s) :
    I (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => exact base
  | cons a xs ih => exact ih _ (closed s a base)

theorem boundedAdditionNoWrap (a b h modulus : Nat)
    (ha : a ≤ h) (hb : b ≤ h) (hm : h+h < modulus) :
    (a+b) % modulus ≤ (h+h) % modulus ∧
      ((a+b) % modulus = (h+h) % modulus → a=h ∧ b=h) := by
  have hab : a+b < modulus := by omega
  rw [Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hm]
  omega

end HittingXor
