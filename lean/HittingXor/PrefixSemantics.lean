import Std.Tactic

namespace HittingXor

abbrev Count := List Bool → Nat

def capacity (n : Nat) (p : List Bool) : Nat := 2 ^ (n - p.length)

/-- Semantic bound induced by the local recurrence and the leaf bound.
    This is not a statement about an EF or ER derivation. -/
theorem prefixBound (S : Count) (n : Nat)
    (recurrence : ∀ p : List Bool, p.length < n →
      S p = S (p ++ [false]) + S (p ++ [true]))
    (leaf : ∀ p : List Bool, p.length = n → S p ≤ 1)
    (d : Nat) (p : List Bool) (hd : p.length + d = n) :
    S p ≤ capacity n p := by
  induction d generalizing p with
  | zero =>
    have hp : p.length = n := by omega
    simpa [capacity, hp] using leaf p hp
  | succ d ih =>
    have hf : (p ++ [false]).length + d = n := by simp; omega
    have ht : (p ++ [true]).length + d = n := by simp; omega
    have left := ih (p ++ [false]) hf
    have right := ih (p ++ [true]) ht
    have hchild : n - (p.length + 1) = d := by omega
    have hparent : n - p.length = d + 1 := by omega
    have hs := recurrence p (by omega)
    simp [capacity, hchild] at left right
    simp [capacity, hparent, Nat.pow_succ]
    omega

/-- The algebraic step for descending from a saturated parent. -/
theorem saturatedPair (a b h : Nat) (ha : a ≤ h) (hb : b ≤ h)
    (hs : a + b = h + h) : a = h ∧ b = h := by omega

/-- Derived root-to-leaf saturation for any assignment in the abstract count family. -/
theorem saturatedAt (S : Count) (n : Nat)
    (recurrence : ∀ p : List Bool, p.length < n →
      S p = S (p ++ [false]) + S (p ++ [true]))
    (leaf : ∀ p : List Bool, p.length = n → S p ≤ 1)
    (tail p : List Bool) (hfit : p.length + tail.length ≤ n)
    (hfull : S p = capacity n p) :
    S (p ++ tail) = capacity n (p ++ tail) := by
  induction tail generalizing p with
  | nil => simpa using hfull
  | cons z tail ih =>
    have hlt : p.length < n := by simp at hfit; omega
    let h := 2 ^ (n - (p.length + 1))
    have hd : n - p.length = (n - (p.length + 1)) + 1 := by omega
    have hc : capacity n p = h + h := by
      simp [capacity, hd, Nat.pow_succ, h, Nat.mul_succ]
    have cf : capacity n (p ++ [false]) = h := by simp [capacity, h]
    have ct : capacity n (p ++ [true]) = h := by simp [capacity, h]
    have hhf : (p ++ [false]).length + (n - (p.length + 1)) = n := by simp; omega
    have hht : (p ++ [true]).length + (n - (p.length + 1)) = n := by simp; omega
    have bf := prefixBound S n recurrence leaf _ _ hhf
    have bt := prefixBound S n recurrence leaf _ _ hht
    rw [cf] at bf
    rw [ct] at bt
    have rr := recurrence p hlt
    rw [hfull, hc] at rr
    have b := saturatedPair _ _ _ bf bt rr.symm
    have nz : S (p ++ [z]) = capacity n (p ++ [z]) := by
      cases z
      · exact b.1.trans cf.symm
      · exact b.2.trans ct.symm
    have next := ih (p ++ [z]) (by simp at hfit ⊢; omega) nz
    simpa [List.append_assoc] using next

end HittingXor
