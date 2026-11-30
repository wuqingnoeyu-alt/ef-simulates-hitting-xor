import HittingXor.AffineCount
import HittingXor.ErKernel

namespace HittingXor.Affine

def valWord (n : Nat) (ρ : ER.Valuation) : List Bool :=
  List.ofFn (fun i : Fin n => ρ i.val)

def Apart (n : Nat) (a b : System) : Prop :=
  ∀ x : List Bool, x.length = n → holds a x = true → holds b x = false

structure Certificate (n : Nat) (f : ER.Cnf) where
  flats : List System
  disjoint : flats.Pairwise (Apart n)
  links : ∀ a ∈ flats, ∃ c ∈ f, ∀ ρ,
    holds a (valWord n ρ) = true → ¬ ER.satisfies ρ c
  fullVolume : (flats.map (count n)).sum = 2 ^ n

theorem memCube (n : Nat) (x : List Bool) : x ∈ cube n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [cube]
  | succ n ih =>
    cases x with
    | nil => simp [cube]
    | cons b bs => cases b <;> simp [cube, ih]

theorem cubeLength (n : Nat) : (cube n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube, ih, Nat.pow_succ, Nat.mul_succ]

def hits (fs : List System) (x : List Bool) : Nat :=
  (fs.map (fun a => digit (holds a x))).sum

private theorem hitsZero (fs : List System) (x : List Bool)
    (h : ∀ a ∈ fs, holds a x = false) : hits fs x = 0 := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change digit (holds a x) + hits fs x = 0
    simp [ha, ht, digit]

theorem hitBound (fs : List System) (x : List Bool) (n : Nat)
    (hd : fs.Pairwise (Apart n)) (hl : x.length = n) : hits fs x ≤ 1 := by
  induction fs with
  | nil => simp [hits]
  | cons a fs ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hd
    change digit (holds a x) + hits fs x ≤ 1
    cases hax : holds a x with
    | false => simpa [hax, digit] using ih ht
    | true =>
      have hz := hitsZero fs x (fun b hb => h b hb x hl hax)
      simp [hax, digit, hz]

private theorem sumAdd {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem tallySum {α : Type} (f : α → Bool) (xs : List α) :
    tally f xs = (xs.map (fun x => digit (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally, ih]

private theorem sumVolumes (fs : List System) (xs : List (List Bool)) :
    (fs.map (fun a => tally (holds a) xs)).sum = (xs.map (hits fs)).sum := by
  induction fs with
  | nil => induction xs with
    | nil => rfl
    | cons x xs ih =>
      change 0 = 0 + (xs.map (hits [])).sum
      simpa using ih
  | cons a fs ih =>
    change tally (holds a) xs + (fs.map (fun b => tally (holds b) xs)).sum =
      (xs.map (fun x => digit (holds a x) + hits fs x)).sum
    rw [sumAdd, tallySum, ih]
private theorem sumUpper {α : Type} (f : α → Nat) (xs : List α)
    (b : ∀ x ∈ xs, f x ≤ 1) : (xs.map f).sum ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := b x (by simp)
    have ht := ih (fun y hy => b y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem eachFull {α : Type} (f : α → Nat) (xs : List α)
    (b : ∀ x ∈ xs, f x ≤ 1) (s : (xs.map f).sum = xs.length) :
    ∀ y ∈ xs, f y = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := b x (by simp)
    have bt : ∀ y ∈ xs, f y ≤ 1 := fun y hy => b y (by simp [hy])
    have t := sumUpper f xs bt
    simp only [List.map_cons, List.sum_cons, List.length_cons] at s
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact ih bt (by omega) y hy

private theorem hitExists (fs : List System) (x : List Bool) (h : hits fs x = 1) :
    ∃ a ∈ fs, holds a x = true := by
  induction fs with
  | nil => simp [hits] at h
  | cons a fs ih =>
    cases ha : holds a x with
    | true => exact ⟨a, by simp, ha⟩
    | false =>
      change digit (holds a x) + hits fs x = 1 at h
      obtain ⟨b, hm, hb⟩ := ih (by simpa [ha, digit] using h)
      exact ⟨b, by simp [hm], hb⟩

/-- Full affine volume and pairwise disjointness imply unique coverage. -/
theorem covers (π : Certificate n f) (x : List Bool) (hl : x.length = n) :
    hits π.flats x = 1 := by
  have hv := π.fullVolume
  have e : count n = fun a => tally (holds a) (cube n) := funext (countCorrect n)
  rw [e] at hv
  rw [sumVolumes, ← cubeLength n] at hv
  exact eachFull (hits π.flats) (cube n)
    (fun y hy => hitBound π.flats y n π.disjoint ((memCube n y).mp hy)) hv
    x ((memCube n x).mpr hl)

/-- Pointwise unique coverage gives back the volume field of the certificate. -/
theorem fullVolumeFromPointwise (n : Nat) (fs : List System)
    (h : ∀ x, x.length = n → hits fs x = 1) : (fs.map (count n)).sum = 2 ^ n := by
  have e : count n = fun a => tally (holds a) (cube n) := funext (countCorrect n)
  rw [e, sumVolumes, ← cubeLength n]
  suffices t : ∀ xs : List (List Bool), (∀ x ∈ xs, x.length = n) →
      (xs.map (hits fs)).sum = xs.length from t _ (fun x hx => (memCube n x).mp hx)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro len
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h x (len _ (List.mem_cons_self ..)),ih (fun x hx => len _ (List.mem_cons_of_mem _ hx))]
    omega

/-- Semantic soundness, separate from the size of an ER proof. -/
theorem sound (π : Certificate n f) (ρ : ER.Valuation) : ¬ ER.model ρ f := by
  intro h
  have hl : (valWord n ρ).length = n := by simp [valWord]
  obtain ⟨a, hm, ha⟩ := hitExists π.flats (valWord n ρ) (covers π _ hl)
  obtain ⟨c, hc, weak⟩ := π.links a hm
  exact weak ρ ha (h c hc)

end HittingXor.Affine
