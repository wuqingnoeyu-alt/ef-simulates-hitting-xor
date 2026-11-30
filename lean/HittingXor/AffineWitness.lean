import HittingXor.AffineCertificate

namespace HittingXor.Affine

/-- Evaluation of a compressed GF(2) combination, one bit per original row. -/
def combination (rs : System) (sel x : List Bool) : Bool :=
  dot sel (rs.map (fun e => deficit e x))

private theorem zerosDot (rs : System) (f : Equation → Bool) :
    dot (rs.map (fun _ => false)) (rs.map f) = false := by
  induction rs with
  | nil => rfl
  | cons a rest ih => simp [dot, bx, ih]

private theorem selectOne (rs : System) (e : Equation) (hm : e ∈ rs) :
    ∃ sel : List Bool, sel.length = rs.length ∧
      ∀ x, combination rs sel x = deficit e x := by
  induction rs with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · refine ⟨true :: rest.map (fun _ => false), by simp, ?_⟩
      intro x
      simp [combination, dot, zerosDot, bx]
    · obtain ⟨s,hs,hspec⟩ := ih h
      refine ⟨false :: s, by simp [hs], ?_⟩
      intro x
      change bx (false && deficit a x) (combination rest s x) = deficit e x
      simp [hspec, bx]

private theorem addLength (a b : List Bool) (h : a.length = b.length) :
    (addBits a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [addBits]
  | cons x xs ih =>
    cases b with
    | nil => simp [addBits]
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      simp [addBits, ih _ h']

private theorem bxExchange (a b c d : Bool) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xorCancel (a b c : Bool) : bx a b = bx (bx c a) (bx c b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem eliminateDeficit (p e : Equation) (hp : head p = true) (b : Bool) (x : List Bool) :
    deficit (eliminate p e) x =
      bx (deficit e (b :: x)) (head e && deficit p (b :: x)) := by
  rw [evalCons e, evalCons p]
  cases he : head e with
  | false => simp [eliminate, deficit, residual, he, bx]
  | true =>
    simp only [eliminate, he, if_true, Bool.true_and, hp, deficit, dotAdd, residual]
    rw [bxExchange]
    exact xorCancel _ _ b

private theorem stepXor (s a h w u v : Bool) :
    bx (s && bx a (h && w)) (bx u (v && w)) =
      bx (bx (s && a) u) (bx (s && h) v && w) := by
  cases s <;> cases a <;> cases h <;> cases w <;> cases u <;> cases v <;> decide

private theorem eliminationCombination (rs : System) (s : List Bool)
    (p : Equation) (hp : head p = true) (b : Bool) (x : List Bool) :
    combination (rs.map (eliminate p)) s x =
      bx (combination rs s (b :: x))
        (dot s (rs.map head) && deficit p (b :: x)) := by
  induction rs generalizing s with
  | nil => cases s <;> rfl
  | cons e rest ih =>
    cases s with
    | nil => rfl
    | cons u tail =>
      change bx (u && deficit (eliminate p e) x) (combination (rest.map (eliminate p)) tail x) =
        bx (bx (u && deficit e (b :: x)) (combination rest tail (b :: x)))
          (bx (u && head e) (dot tail (rest.map head)) && deficit p (b :: x))
      rw [eliminateDeficit p e hp b x, ih tail]
      exact stepXor _ _ _ _ _ _

private theorem noPivotCombination (rs : System) (s : List Bool) (h : pivot rs = none)
    (b : Bool) (x : List Bool) :
    combination (rs.map (fun e => restrict e false)) s x =
      combination rs s (b :: x) := by
  unfold combination
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have hhead := pivotNone h e he
  change deficit (restrict e false) x = deficit e (b :: x)
  rw [evalCons]
  simp [restrict, deficit, residual, hhead, bx]

/-- Inconsistency implies a width-r row-combination witness of 0=1,
    where r is the number of input rows. No expanded elimination tree. -/
theorem inconsistencyWitness (n : Nat) (rs : System) (hz : count n rs = 0) :
    ∃ s : List Bool, s.length = rs.length ∧
      ∀ x : List Bool, x.length = n → combination rs s x = true := by
  induction n generalizing rs with
  | zero =>
    have hb : ∃ e ∈ rs, deficit e [] = true := by
      by_cases h : ∃ e ∈ rs, deficit e [] = true
      · exact h
      · have hf : holds rs [] = true := by
          unfold holds
          apply List.all_eq_true.mpr
          intro e he
          cases hh : deficit e [] with
          | false => simp [ok, hh]
          | true => exact False.elim (h ⟨e,he,hh⟩)
        simp [count, hf, digit] at hz
    obtain ⟨e,hm,he⟩ := hb
    obtain ⟨s,hs,hw⟩ := selectOne rs e hm
    refine ⟨s,hs,?_⟩
    intro x hx
    have hx0 : x = [] := by cases x <;> simp_all
    subst x
    exact (hw []).trans he
  | succ n ih =>
    cases hp : pivot rs with
    | none =>
      have hc : 2 * count n (rs.map (fun e => restrict e false)) = 0 := by
        simpa [count, hp] using hz
      have hr : count n (rs.map (fun e => restrict e false)) = 0 := by omega
      obtain ⟨s,hs,hw⟩ := ih _ hr
      refine ⟨s,by simpa using hs,?_⟩
      intro x hx
      cases x with
      | nil => simp at hx
      | cons b tail =>
        have ht : tail.length = n := by simpa using hx
        exact (noPivotCombination rs s hp b tail).symm.trans (hw tail ht)
    | some p =>
      have hr : count n (rs.map (eliminate p)) = 0 := by simpa [count,hp] using hz
      obtain ⟨s,hs,hw⟩ := ih _ hr
      have hlen : s.length = rs.length := by simpa using hs
      obtain ⟨hm,hhead⟩ := pivotSome hp
      obtain ⟨u,hu,huval⟩ := selectOne rs p hm
      cases hmask : dot s (rs.map head) with
      | false =>
        refine ⟨s,hlen,?_⟩
        intro x hx
        cases x with
        | nil => simp at hx
        | cons b tail =>
          have ht : tail.length = n := by simpa using hx
          have e := eliminationCombination rs s p hhead b tail
          have z := hw tail ht
          simpa [hmask, bx, e] using z
      | true =>
        refine ⟨addBits s u,addLength s u (hlen.trans hu.symm) |>.trans hlen,?_⟩
        intro x hx
        cases x with
        | nil => simp at hx
        | cons b tail =>
          have ht : tail.length = n := by simpa using hx
          have e := eliminationCombination rs s p hhead b tail
          have z := hw tail ht
          have hmix : combination rs (addBits s u) (b :: tail) =
              bx (combination rs s (b :: tail)) (combination rs u (b :: tail)) := by
            exact dotAdd s u _
          rw [hmix, huval]
          simpa [hmask, e] using z

private theorem tallyZeroOn {α : Type} (f : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f x = false) : tally f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [tally, hx, ht, digit]

theorem countOfNoSolution (n : Nat) (rs : System)
    (h : ∀ x, x.length = n → holds rs x = false) : count n rs = 0 := by
  rw [countCorrect, volume]
  exact tallyZeroOn _ _ (fun x hx => h x ((memCube n x).mp hx))

/-- Disjoint flats admit a single inconsistent row combination on the joined system. -/
theorem disjointWitness (n : Nat) (a b : System) (h : Apart n a b) :
    ∃ s : List Bool, s.length = a.length + b.length ∧
      ∀ x, x.length = n → combination (a ++ b) s x = true := by
  have z := countOfNoSolution n (a ++ b) (by
    intro x hl
    unfold holds
    rw [List.all_append]
    cases hx : holds a x
    · change (holds a x && holds b x) = false
      simp [hx]
    · change (holds a x && holds b x) = false
      simp [hx, h x hl hx])
  obtain ⟨s,hs,hw⟩ := inconsistencyWitness n (a ++ b) z
  exact ⟨s,by simpa using hs,hw⟩

private theorem combinationZero (rs : System) (s x : List Bool) (h : holds rs x = true) :
    combination rs s x = false := by
  induction rs generalizing s with
  | nil => cases s <;> rfl
  | cons e rest ih =>
    cases s with
    | nil => rfl
    | cons u tail =>
      change (ok e x && holds rest x) = true at h
      have hr : holds rest x = true := by
        cases hh : holds rest x <;> simp_all
      have he : ok e x = true := by simpa [hr] using h
      have hz : deficit e x = false := by
        cases h' : deficit e x <;> simp_all [ok]
      change bx (u && deficit e x) (combination rest tail x) = false
      simp [hz, ih tail hr, bx]

/-- Entailed affine equations have a width-r witness when the source flat is nonempty.
    In particular choose a unit-coordinate equation for a linked CNF literal. -/
theorem entailmentWitness (n : Nat) (rs : System) (e : Equation)
    (nonempty : ∃ x, x.length = n ∧ holds rs x = true)
    (entails : ∀ x, x.length = n → holds rs x = true → ok e x = true) :
    ∃ s : List Bool, s.length = rs.length ∧
      ∀ x, x.length = n → combination rs s x = deficit e x := by
  let opp : Equation := ⟨e.bits, !e.rhs⟩
  have ho (x : List Bool) : deficit opp x = !deficit e x := by
    change bx (dot e.bits x) (!e.rhs) = !bx (dot e.bits x) e.rhs
    cases dot e.bits x <;> cases e.rhs <;> rfl
  have z := countOfNoSolution n (opp :: rs) (by
    intro x hx
    change (ok opp x && holds rs x) = false
    cases h : holds rs x
    · simp [h]
    · have t : deficit e x = false := by
        have t' := entails x hx h
        cases q : deficit e x <;> simp_all [ok]
      simp [ok, ho, t])
  obtain ⟨s,hs,hw⟩ := inconsistencyWitness n (opp :: rs) z
  cases s with
  | nil => simp at hs
  | cons b rest =>
    have hm : rest.length = rs.length := by simpa using hs
    cases b with
    | false =>
      obtain ⟨x,hx,hit⟩ := nonempty
      have hh := hw x hx
      change bx (false && deficit opp x) (combination rs rest x) = true at hh
      simp [combinationZero rs rest x hit, bx] at hh
    | true =>
      refine ⟨rest,hm,?_⟩
      intro x hx
      have hh := hw x hx
      change bx (true && deficit opp x) (combination rs rest x) = true at hh
      simp only [Bool.true_and, ho] at hh
      cases he : deficit e x <;> cases hc : combination rs rest x <;>
        simp_all [bx]

end HittingXor.Affine
