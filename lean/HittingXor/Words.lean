import HittingXor.FsmArith

namespace HittingXor.Word

/-- Unsigned little-endian word value. -/
def value : List Bool → Nat
  | [] => 0
  | a :: as => digit a + 2 * value as

theorem digitBound (a : Bool) : digit a ≤ 1 := by cases a <;> decide

theorem valueBound (a : List Bool) : value a < 2 ^ a.length := by
  induction a with
  | nil => decide
  | cons x xs ih =>
    have h := digitBound x
    simp only [value, List.length_cons, Nat.pow_succ]
    omega

theorem appendBit (w : List Bool) (b : Bool) :
    value (w ++ [b]) = value w + 2 ^ w.length * digit b := by
  induction w with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, List.length_cons, Nat.pow_succ, ih]
    rw [show (2 ^ xs.length * 2) * digit b =
      2 * (2 ^ xs.length * digit b) by ac_rfl]
    omega

def ripple : List Bool → List Bool → Bool → List Bool × Bool
  | a :: as, b :: bs, c =>
    let col := addBit a b c
    let rest := ripple as bs col.2
    (col.1 :: rest.1, rest.2)
  | _, _, c => ([], c)

theorem rippleLength (a b : List Bool) (c : Bool) (h : a.length = b.length) :
    (ripple a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hs : xs.length = ys.length := by simpa using h
      simp [ripple, ih ys _ hs]

/-- The emitted ripple gate pattern computes the exact sum including carry. -/
theorem rippleExact (a b : List Bool) (c : Bool) (h : a.length = b.length) :
    value (ripple a b c).1 + 2 ^ a.length * digit (ripple a b c).2 =
      value a + value b + digit c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [ripple, value]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hs : xs.length = ys.length := by simpa using h
      have hrest := ih ys (addBit x y c).2 hs
      have hcol := columnCorrect x y c
      simp only [ripple, value, List.length_cons, Nat.pow_succ]
      rw [show (2 ^ xs.length * 2) * digit (ripple xs ys (addBit x y c).2).2 =
        2 * (2 ^ xs.length * digit (ripple xs ys (addBit x y c).2).2) by ac_rfl]
      omega

/-- The least-significant-first comparator overwrites the previous answer
    exactly when the new, more significant bits differ. -/
def leColumn (a b prev : Bool) : Bool :=
  (!a && b) || (!(a != b) && prev)

theorem leColumnCorrect (a b : List Bool) (u v prev : Bool)
    (h : a.length = b.length) (hp : prev = true ↔ value a ≤ value b) :
    leColumn u v prev = true ↔ value (a ++ [u]) ≤ value (b ++ [v]) := by
  rw [appendBit, appendBit, ← h]
  have ha := valueBound a
  have hb := valueBound b
  rw [← h] at hb
  cases u <;> cases v <;>
    simp [leColumn, digit, hp] <;> omega

end HittingXor.Word
