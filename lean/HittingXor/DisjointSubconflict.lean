import HittingXor.SelectedConflict

namespace HittingXor.ER

/-- Select exactly the equations named by the existing GF(2) witness. -/
def selectWitnessRows : Affine.System → List Bool → Affine.System
  | e :: es, pick :: picks =>
    if pick then e :: selectWitnessRows es picks else selectWitnessRows es picks
  | _, _ => []

theorem selectWitnessRowsLength (rs : Affine.System) (picks : List Bool) :
    (selectWitnessRows rs picks).length ≤ rs.length := by
  induction rs generalizing picks with
  | nil => simp [selectWitnessRows]
  | cons e es ih =>
    cases picks with
    | nil => simp [selectWitnessRows]
    | cons p ps =>
      have bound := ih ps
      cases p <;> simp [selectWitnessRows] <;> omega

private theorem prefixCons (x : α) (xs : List α) (value : α → Bool)
    (k : Nat) (bound : k ≤ xs.length) :
    prefixParity (fun i : Fin (x::xs).length => value ((x::xs)[i.val])) (k+1) =
      xor (value x) (prefixParity (fun i : Fin xs.length => value (xs[i.val])) k) := by
  induction k with
  | zero => simp [prefixParity]
  | succ k ih =>
    have hk : k+1 < (x::xs).length := by simp; omega
    have hl : k < xs.length := by omega
    have step (rs : List α) (j : Nat) (h : j < rs.length) :
        prefixParity (fun i : Fin rs.length => value rs[i.val]) (j+1) =
          xor (prefixParity (fun i : Fin rs.length => value rs[i.val]) j) (value rs[j]) := by
      rw [prefixParity,dif_pos h]
    rw [step (x::xs) (k+1) hk,step xs k hl,ih (by omega)]
    change xor (xor (value x) (prefixParity (fun i : Fin xs.length => value xs[i.val]) k))
        (value xs[k]) = xor (value x) (xor (prefixParity (fun i : Fin xs.length => value xs[i.val]) k)
          (value xs[k]))
    generalize value x = a
    generalize value xs[k] = b
    generalize prefixParity (fun i : Fin xs.length => value xs[i.val]) k = c
    cases a <;> cases b <;> cases c <;> rfl

private theorem prefixSelection (rs : Affine.System) (picks : List Bool)
    (value : Affine.Equation → Bool)
    (empty : value ⟨[],false⟩ = false)
    (sum : ∀ a b, value (Affine.addEquations a b) = xor (value a) (value b)) :
    let chosen := selectWitnessRows rs picks
    prefixParity (fun i : Fin chosen.length => value chosen[i.val]) chosen.length =
      value (Affine.combineRows rs picks) := by
  induction rs generalizing picks with
  | nil => cases picks <;> simpa [selectWitnessRows,Affine.combineRows,prefixParity] using empty.symm
  | cons x xs ih =>
    cases picks with
    | nil => simpa [selectWitnessRows,Affine.combineRows,prefixParity] using empty.symm
    | cons p ps =>
      cases p with
      | false => simpa [selectWitnessRows,Affine.combineRows] using ih ps
      | true =>
        simp only [selectWitnessRows,Affine.combineRows,if_true]
        rw [sum]
        exact (prefixCons x _ value _ (Nat.le_refl _)).trans
          (congrArg (xor (value x)) (ih ps))

private theorem bitAdd (a b : List Bool) (j : Nat) :
    (Affine.addBits a b)[j]?.getD false = xor (a[j]?.getD false) (b[j]?.getD false) := by
  induction j generalizing a b with
  | zero =>
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons y ys => cases y <;> simp [Affine.addBits,Affine.bx]
    | cons x xs => cases b with
      | nil => cases x <;> simp [Affine.addBits,Affine.bx]
      | cons y ys => cases x <;> cases y <;> simp [Affine.addBits,Affine.bx]
  | succ j ih =>
    cases a with
    | nil => simp [Affine.addBits]
    | cons x xs =>
      cases b with
      | nil => simp [Affine.addBits,xor]
      | cons y ys => simpa [Affine.addBits] using ih xs ys

private theorem getDefaultZero (a : List Bool) (w j : Nat) (hj : j < w)
    (zero : ∀ b ∈ a.take w, b = false) : a[j]?.getD false = false := by
  by_cases h : j < a.length
  · rw [List.getElem?_eq_getElem h]
    apply zero
    apply List.mem_iff_getElem.mpr
    have len : j < (a.take w).length := by rw [List.length_take]; omega
    exact ⟨j,len,by simp⟩
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Starting with only disjointness on the input variables, use the
    existing witness theorem to select rows and build their ER conflict.
    This hit gate denotes the selected subsystem, not either original flat. -/
theorem emitDisjointSubconflict (ws : List Nat) (a b : Affine.System)
    (apart : Affine.Apart ws.length a b) (bounded : ∀ j ∈ ws, j < n) (lo hi : Fin n)
    (zeroBit : [(lo.val,false)] ∈ f) (oneBit : [(hi.val,true)] ∈ f) :
    ∃ picks : List Bool, ∃ m, ∃ p : Circuit n m, ∃ hit : Fin m,
      picks.length = a.length+b.length ∧
      m ≤ n+ws.length*(5*(2*(a.length+b.length)+1))+(a.length+b.length) ∧
      (∀ v, v lo.val = false → v hi.val = true →
        (p.evaluate v hit.val = true ↔
          Affine.holds (selectWitnessRows (a++b) picks) (ws.map v) = true)) ∧
      ∃ g, ∃ t : Trace (p.output f) g, [(hit.val,false)] ∈ g ∧
        t.cost ≤ 8*(a.length+b.length+2)+
          ws.length*((a.length+b.length+2)*(128*(35*(2*(a.length+b.length)+1)+21)))+
          (a.length+b.length)*(a.length+b.length+1)+19*(a.length+b.length)+2 := by
  obtain ⟨picks,plen,pos,neg⟩ := Affine.normalizedDisjointWitness ws.length a b apart
  let chosen := selectWitnessRows (a++b) picks
  let rows : Fin chosen.length → Affine.Equation := fun i => chosen[i.val]
  have one : prefixParity (fun i => (rows i).rhs) chosen.length = true := by
    rw [show _ = (Affine.combineRows (a++b) picks).rhs from
      prefixSelection (a++b) picks (fun e => e.rhs) rfl (fun x y => by
        change Affine.bx x.rhs y.rhs = xor x.rhs y.rhs
        cases x.rhs <;> cases y.rhs <;> rfl)]
    exact pos
  have zero (j : Fin ws.length) :
      prefixParity (fun i => (rows i).bits[j.val]?.getD false) chosen.length = false := by
    rw [show _ = (Affine.combineRows (a++b) picks).bits[j.val]?.getD false from
      prefixSelection (a++b) picks (fun e => e.bits[j.val]?.getD false) (by
        cases j.val <;> rfl) (fun x y => bitAdd x.bits y.bits j.val)]
    exact getDefaultZero _ _ _ j.isLt neg
  obtain ⟨m,p,hit,sz,ev,g,t,denied,cost⟩ :=
    emitSelectedConflict ws rows bounded lo hi zeroBit oneBit one zero
  have size : chosen.length ≤ a.length+b.length := by
    simpa [chosen] using selectWitnessRowsLength (a++b) picks
  have holds (rs : Affine.System) (v : List Bool) :
      Affine.holds rs v = true ↔ ∀ i : Fin rs.length, Affine.deficit rs[i.val] v = false := by
    -- The all-rows check uses exactly the same padded parity deficit.
    change rs.all (fun e => Affine.ok e v) = true ↔ _
    rw [List.all_eq_true]
    have okEq (e : Affine.Equation) : Affine.ok e v = true ↔ Affine.deficit e v = false := by
      unfold Affine.ok Affine.deficit Affine.bx
      cases Affine.dot e.bits v <;> cases e.rhs <;> decide
    constructor
    · intro h i
      exact (okEq _).mp (h _ (List.getElem_mem i.isLt))
    · intro h e he
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
      exact (okEq _).mpr (h ⟨i,hi⟩)
  have width : 5*(2*chosen.length+1) ≤ 5*(2*(a.length+b.length)+1) := by omega
  have a0 : 8*(chosen.length+2) ≤ 8*(a.length+b.length+2) := by omega
  have a1 : chosen.length+2 ≤ a.length+b.length+2 := by omega
  have a2 : 128*(35*(2*chosen.length+1)+21) ≤ 128*(35*(2*(a.length+b.length)+1)+21) := by omega
  have a3 : chosen.length+1 ≤ a.length+b.length+1 := by omega
  exact ⟨picks,m,p,hit,plen,sz ▸ Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ width)) size,
    fun v vl vh => (ev v vl vh).trans (holds chosen _).symm,g,t,denied,
    Nat.le_trans cost (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a0
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul a1 a2))) (Nat.mul_le_mul size a3)) (Nat.mul_le_mul_left _ size))
      (Nat.le_refl _))⟩

private def leftExample : Affine.System := [⟨[true],false⟩,⟨[false,true],false⟩]
private def rightExample : Affine.System := [⟨[true,true],true⟩]

/-- The caller supplies disjointness, not a selector or a proof trace. -/
example : ∃ m, ∃ p : Circuit 4 m, ∃ hit : Fin m,
    ∃ g, ∃ _ : Trace (p.output [[(0,false)],[(1,true)]]) g, [(hit.val,false)] ∈ g := by
  have apart : Affine.Apart 2 leftExample rightExample := by
    intro x hx
    cases x with
    | nil => cases hx
    | cons a tail =>
      cases tail with
      | nil => cases hx
      | cons b tail =>
        cases tail with
        | nil => cases a <;> cases b <;> decide
        | cons c tail => simp at hx
  obtain ⟨_,m,p,hit,_,_,_,g,t,denied,_⟩ :=
    emitDisjointSubconflict (n := 4) (f := [[(0,false)],[(1,true)]])
      [2,3] leftExample rightExample apart
      (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> decide)
      0 1 (by decide) (by decide)
  exact ⟨m,p,hit,g,t,denied⟩

end HittingXor.ER
