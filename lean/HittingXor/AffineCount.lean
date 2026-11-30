import HittingXor.FsmArith

namespace HittingXor.Affine

def bx (a b : Bool) : Bool := a != b

def dot : List Bool → List Bool → Bool
  | a :: as, x :: xs => bx (a && x) (dot as xs)
  | _, _ => false

def addBits : List Bool → List Bool → List Bool
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => bx a b :: addBits as bs

private theorem dotStep (a b z x y : Bool) :
    bx (bx a b && z) (bx x y) = bx (bx (a && z) x) (bx (b && z) y) := by
  cases a <;> cases b <;> cases z <;> cases x <;> cases y <;> decide

theorem dotAdd (a b x : List Bool) :
    dot (addBits a b) x = bx (dot a x) (dot b x) := by
  induction x generalizing a b with
  | nil => cases a <;> cases b <;> rfl
  | cons z x ih =>
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons b bs => simp [addBits, dot, bx]
    | cons a as =>
      cases b with
      | nil => simp [addBits, dot, bx]
      | cons b bs =>
        simp only [addBits, dot, ih]
        exact dotStep a b z (dot as x) (dot bs x)

structure Equation where
  bits : List Bool
  rhs : Bool
  deriving Repr, DecidableEq

abbrev System := List Equation

def head (e : Equation) : Bool := e.bits.headD false
def tail (e : Equation) : List Bool := e.bits.drop 1
def deficit (e : Equation) (x : List Bool) : Bool := bx (dot e.bits x) e.rhs
def ok (e : Equation) (x : List Bool) : Bool := !deficit e x
def holds (rows : System) (x : List Bool) : Bool := rows.all (fun e => ok e x)
def residual (e : Equation) (x : List Bool) : Bool := bx (dot (tail e) x) e.rhs

private theorem bxAssoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bxExchange (a b c d : Bool) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem evalCons (e : Equation) (b : Bool) (x : List Bool) :
    deficit e (b :: x) = bx (head e && b) (residual e x) := by
  cases e with
  | mk coeff rhs =>
    cases coeff with
    | nil => cases rhs <;> cases b <;> rfl
    | cons a as => exact bxAssoc (a && b) (dot as x) rhs

def restrict (e : Equation) (b : Bool) : Equation :=
  ⟨tail e, bx (head e && b) e.rhs⟩

theorem restrictCorrect (e : Equation) (b : Bool) (x : List Bool) :
    ok (restrict e b) x = ok e (b :: x) := by
  unfold ok deficit restrict
  change (!bx (dot (tail e) x) (bx (head e && b) e.rhs)) =
    !deficit e (b :: x)
  rw [evalCons]
  unfold residual
  cases head e && b <;> cases dot (tail e) x <;> cases e.rhs <;> rfl

def conditioned (rows : System) (p : List Bool) : System :=
  p.foldl (fun rs b => rs.map (fun e => restrict e b)) rows

private theorem holdsMap (rs : System) (f : Equation → Equation)
    (x y : List Bool) (h : ∀ e, ok (f e) x = ok e y) :
    holds (rs.map f) x = holds rs y := by
  induction rs with
  | nil => rfl
  | cons e es ih =>
    change (ok (f e) x && holds (es.map f) x) = (ok e y && holds es y)
    rw [h, ih]

theorem holdsAfter (rows : System) (p x : List Bool) :
    holds (conditioned rows p) x = holds rows (p ++ x) := by
  have one (rs : System) (b : Bool) (y : List Bool) :
      holds (rs.map (fun e => restrict e b)) y = holds rs (b :: y) :=
    holdsMap rs _ y (b :: y) (fun e => restrictCorrect e b y)
  induction p generalizing rows with
  | nil => rfl
  | cons b p ih =>
    change holds (conditioned (rows.map (fun e => restrict e b)) p) x =
      holds rows (b :: (p ++ x))
    rw [ih, one]

def pivot : System → Option Equation
  | [] => none
  | e :: es => if head e then some e else pivot es

theorem pivotSome {rs : System} {p : Equation} (h : pivot rs = some p) :
    p ∈ rs ∧ head p = true := by
  induction rs with
  | nil => simp [pivot] at h
  | cons e es ih =>
    by_cases he : head e = true
    · simp [pivot, he] at h
      subst p
      exact ⟨by simp, he⟩
    · have h' : pivot es = some p := by simpa [pivot, he] using h
      obtain ⟨hm, ht⟩ := ih h'
      exact ⟨by simp [hm], ht⟩

theorem pivotNone {rs : System} (h : pivot rs = none) :
    ∀ e ∈ rs, head e = false := by
  induction rs with
  | nil => simp
  | cons e es ih =>
    cases he : head e with
    | true => simp [pivot, he] at h
    | false =>
      have h' : pivot es = none := by simpa [pivot, he] using h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · exact he
      · exact ih h' d hm

def eliminate (p e : Equation) : Equation :=
  if head e then ⟨addBits (tail e) (tail p), bx e.rhs p.rhs⟩
  else ⟨tail e, e.rhs⟩

theorem eliminateAtPivot (p e : Equation) (x : List Bool) :
    ok (eliminate p e) x = ok e (residual p x :: x) := by
  unfold ok
  rw [evalCons]
  cases he : head e with
  | false => simp [eliminate, he, residual, deficit, bx]
  | true =>
    simp only [eliminate, he, if_true, Bool.true_and, deficit, dotAdd, residual]
    rw [bxExchange]
    have c (u v : Bool) : bx u v = bx v u := by cases u <;> cases v <;> decide
    rw [c (bx (dot (tail e) x) e.rhs) (bx (dot (tail p) x) p.rhs)]

private theorem holdsRows (rs : System) (x : List Bool) :
    holds rs x = true ↔ ∀ e ∈ rs, ok e x = true := by
  simp only [holds, List.all_eq_true]

theorem pivotExtension (rs : System) (p : Equation) (h : pivot rs = some p)
    (b : Bool) (x : List Bool) :
    holds rs (b :: x) = true ↔
    b = residual p x ∧ holds (rs.map (eliminate p)) x = true := by
  obtain ⟨hp, hhead⟩ := pivotSome h
  have selected : holds (rs.map (eliminate p)) x = holds rs (residual p x :: x) :=
    holdsMap rs (eliminate p) x (residual p x :: x) (fun e => eliminateAtPivot p e x)
  constructor
  · intro hs
    have ep := (holdsRows _ _).mp hs p hp
    have ep' : !bx b (residual p x) = true := by simpa [ok, evalCons, hhead] using ep
    have eb : b = residual p x := by
      cases hb : b <;> cases hx : residual p x <;> simp [bx, hb, hx] at *
    exact ⟨eb, by simpa [selected, ← eb] using hs⟩
  · rintro ⟨rfl, he⟩
    simpa [selected] using he

def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((cube n).map (false :: ·)) ++ ((cube n).map (true :: ·))

def tally {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => digit (f a) + tally f as

theorem tallyAppend {α : Type} (f : α → Bool) (a b : List α) :
    tally f (a ++ b) = tally f a + tally f b := by
  induction a with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

theorem tallyMap {α β : Type} (f : β → Bool) (g : α → β) (xs : List α) :
    tally f (xs.map g) = tally (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally, ih]

theorem tallyPointwise {α : Type} (xs : List α) (f g h : α → Bool)
    (eq : ∀ x, digit (f x) + digit (g x) = digit (h x)) :
    tally f xs + tally g xs = tally h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tally]
    have hx := eq x
    omega

def volume (rs : System) (n : Nat) : Nat := tally (holds rs) (cube n)

def count : Nat → System → Nat
  | 0, rs => digit (holds rs [])
  | n+1, rs =>
    match pivot rs with
    | none => 2 * count n (rs.map (fun e => restrict e false))
    | some p => count n (rs.map (eliminate p))

theorem noPivotSame (rs : System) (h : pivot rs = none) (x : List Bool) :
    holds rs (false :: x) = holds rs (true :: x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [holdsRows]
  have eq (e : Equation) (he : e ∈ rs) : ok e (false :: x) = ok e (true :: x) := by
    simp [ok, evalCons, pivotNone h e he]
  constructor <;> intro hf e he
  · rw [← eq e he]; exact hf e he
  · rw [eq e he]; exact hf e he

/-- Gaussian column elimination computes exact finite-cube volume. -/
theorem countCorrect (n : Nat) (rs : System) : count n rs = volume rs n := by
  induction n generalizing rs with
  | zero => simp [count, volume, cube, tally]
  | succ n ih =>
    unfold volume
    simp only [cube, tallyAppend, tallyMap, count]
    cases hp : pivot rs with
    | none =>
      simp only [ih, volume]
      have h1 : holds (rs.map (fun e => restrict e false)) =
          fun x => holds rs (false :: x) := by
        funext x
        exact holdsAfter rs [false] x
      have h2 : (fun x => holds rs (false :: x)) =
          fun x => holds rs (true :: x) := funext (noPivotSame rs hp)
      rw [h1, ← h2, Nat.two_mul]
    | some p =>
      simp only [ih, volume]
      apply Eq.symm
      apply tallyPointwise
      intro x
      have h0 := pivotExtension rs p hp false x
      have h1 := pivotExtension rs p hp true x
      cases hb : residual p x <;> cases e : holds (rs.map (eliminate p)) x <;>
        cases a : holds rs (false :: x) <;> cases b : holds rs (true :: x) <;>
        simp_all [digit]

/-- Computing a prefix count requires only row restrictions and elimination;
    enumerating the cube is used solely in its specification. -/
theorem prefixCountCorrect (n : Nat) (rs : System) (p : List Bool) :
    count n (conditioned rs p) = tally (fun x => holds rs (p ++ x)) (cube n) := by
  rw [countCorrect, volume]
  have e : holds (conditioned rs p) = fun x => holds rs (p ++ x) :=
    funext (holdsAfter rs p)
  rw [e]

/-- The exact, algorithmic analogue of the prefix recurrence used by the emitter. -/
theorem prefixSplit (n : Nat) (rs : System) (p : List Bool) :
    count (n+1) (conditioned rs p) =
      count n (conditioned rs (p ++ [false])) +
      count n (conditioned rs (p ++ [true])) := by
  simp only [prefixCountCorrect, cube, tallyAppend, tallyMap, List.append_assoc]
  rfl

/-- The size of a nonempty affine flat in the cube is a power of two. -/
theorem countShape (n : Nat) (rs : System) :
    count n rs = 0 ∨ ∃ k ≤ n, count n rs = 2^k := by
  induction n generalizing rs with
  | zero =>
    simp only [count]
    cases h : holds rs [] with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    simp only [count]
    cases h : pivot rs with
    | none =>
      rcases ih (rs.map (fun e => restrict e false)) with z | ⟨k,hk,he⟩
      · simp [z]
      · right
        refine ⟨k+1, by omega, ?_⟩
        simp [he, Nat.pow_succ, Nat.mul_comm]
    | some p =>
      rcases ih (rs.map (eliminate p)) with z | ⟨k,hk,he⟩
      · exact Or.inl z
      · exact Or.inr ⟨k,by omega,he⟩

end HittingXor.Affine
