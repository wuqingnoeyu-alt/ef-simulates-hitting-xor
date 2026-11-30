import HittingXor.AffineWitness

namespace HittingXor.Affine

/-- Add equations including their constant terms; missing coefficients are zero. -/
def addEquations (a b : Equation) : Equation :=
  ⟨addBits a.bits b.bits, bx a.rhs b.rhs⟩

theorem addEquationsDeficit (a b : Equation) (x : List Bool) :
    deficit (addEquations a b) x = bx (deficit a x) (deficit b x) := by
  simp only [deficit, addEquations, dotAdd]
  generalize dot a.bits x = u
  generalize dot b.bits x = v
  cases u <;> cases v <;> cases a.rhs <;> cases b.rhs <;> decide

/-- Normalize the witness to one coefficient row, not an expanded expression. -/
def combineRows : System → List Bool → Equation
  | e :: es, s :: ss =>
      let tail := combineRows es ss
      if s then addEquations e tail else tail
  | _, _ => ⟨[], false⟩

theorem combineRowsCorrect (rs : System) (s x : List Bool) :
    deficit (combineRows rs s) x = combination rs s x := by
  induction rs generalizing s with
  | nil => cases s <;> cases x <;> rfl
  | cons e es ih =>
    cases s with
    | nil => cases x <;> rfl
    | cons b bs =>
      change deficit (if b then addEquations e (combineRows es bs) else combineRows es bs) x =
        bx (b && deficit e x) (combination es bs x)
      cases b <;> simp [addEquationsDeficit, ih, bx]

private theorem dotRightZeros (as : List Bool) (n : Nat) :
    dot as (List.replicate n false) = false := by
  induction n generalizing as with
  | zero => cases as <;> rfl
  | succ n ih => cases as <;> simp [dot, List.replicate_succ, ih, bx]

/-- A zero parity on the n-cube has no active coefficient. -/
theorem constantDotForcesZero (n : Nat) (as : List Bool)
    (h : ∀ x, x.length = n → dot as x = false) :
    ∀ a ∈ as.take n, a = false := by
  induction n generalizing as with
  | zero => simp
  | succ n ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      let zs := List.replicate n false
      have at1 := h (true :: zs) (by simp [zs])
      have hd : dot bs zs = false := dotRightZeros bs n
      have hb : b = false := by simpa [dot, hd, bx] using at1
      subst b
      have hr := ih bs (fun x hx => by
        simpa [dot, bx] using h (false :: x) (by simp [hx]))
      intro a ha
      simp only [List.take_succ_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · rfl
      · exact hr _ ha

theorem constantRow (n : Nat) (e : Equation) (b : Bool)
    (h : ∀ x, x.length = n → deficit e x = b) :
    e.rhs = b ∧ ∀ a ∈ e.bits.take n, a = false := by
  have at0 := h (List.replicate n false) (by simp)
  have hr : e.rhs = b := by simpa [deficit, dotRightZeros, bx] using at0
  refine ⟨hr, constantDotForcesZero n e.bits ?_⟩
  intro x hx
  have hh := h x hx
  cases hd : dot e.bits x <;> cases b <;> simp_all [deficit, bx]

/-- For a disjoint pair, the selected rows add to the syntactic 0 = 1 row. -/
theorem normalizedDisjointWitness (n : Nat) (a b : System) (h : Apart n a b) :
    ∃ s : List Bool, s.length = a.length + b.length ∧
      (combineRows (a ++ b) s).rhs = true ∧
      ∀ z ∈ (combineRows (a ++ b) s).bits.take n, z = false := by
  obtain ⟨s, hs, hw⟩ := disjointWitness n a b h
  have hz := constantRow n (combineRows (a ++ b) s) true (fun x hx => by
    rw [combineRowsCorrect]
    exact hw x hx)
  exact ⟨s, hs, hz⟩

/-- Entailment uses the same row addition. Its difference from the target
    has zero constant and zero active coefficients. -/
theorem normalizedEntailmentWitness (n : Nat) (rs : System) (e : Equation)
    (nonempty : ∃ x, x.length = n ∧ holds rs x = true)
    (entails : ∀ x, x.length = n → holds rs x = true → ok e x = true) :
    ∃ s : List Bool, s.length = rs.length ∧
      (addEquations (combineRows rs s) e).rhs = false ∧
      ∀ z ∈ (addEquations (combineRows rs s) e).bits.take n, z = false := by
  obtain ⟨s, hs, hw⟩ := entailmentWitness n rs e nonempty entails
  have hz := constantRow n (addEquations (combineRows rs s) e) false (fun x hx => by
    rw [addEquationsDeficit, combineRowsCorrect, hw x hx]
    cases deficit e x <;> rfl)
  exact ⟨s, hs, hz⟩

end HittingXor.Affine
