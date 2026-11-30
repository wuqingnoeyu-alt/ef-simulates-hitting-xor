import HittingXor.SymbolicProjection
import HittingXor.AffineWitness

namespace HittingXor.Affine

/-- Fix the active width before reversing variable order: a missing final
    coefficient is zero, not a coefficient that moves to the other end. -/
def padCoeffs : Nat → List Bool → List Bool
  | 0,_ => []
  | n+1,as => as.headD false :: padCoeffs n (as.drop 1)

@[simp] theorem padCoeffsLength (n : Nat) (as : List Bool) :
    (padCoeffs n as).length = n := by
  induction n generalizing as with
  | zero => rfl
  | succ n ih => simp [padCoeffs,ih]

theorem padCoeffsDot (as x : List Bool) :
    dot (padCoeffs x.length as) x = dot as x := by
  induction x generalizing as with
  | nil => cases as <;> rfl
  | cons b x ih =>
    cases as with
    | nil => simp [padCoeffs,dot,ih,bx]
    | cons a as => simp [padCoeffs,dot,ih]

private theorem dotAppendAligned (as xs bs ys : List Bool) (hlen : as.length = xs.length) :
    dot (as ++ bs) (xs ++ ys) = bx (dot as xs) (dot bs ys) := by
  induction as generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [dot,bx]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.cons_append,dot]
      rw [ih xs (by simpa using hlen)]
      cases h : (a && x) <;> cases p : dot as xs <;> cases q : dot bs ys <;> decide

theorem dotReverseAligned (as xs : List Bool) (hlen : as.length = xs.length) :
    dot as.reverse xs.reverse = dot as xs := by
  induction as generalizing xs with
  | nil => cases xs <;> simp_all [dot]
  | cons a as ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have h : as.length = xs.length := by simpa using hlen
      rw [List.reverse_cons,List.reverse_cons,dotAppendAligned _ _ _ _ (by simpa using h),ih xs h]
      simp only [dot]
      cases e : (a && x) <;> cases q : dot as xs <;> decide

def reverseRow (n : Nat) (e : Equation) : Equation :=
  ⟨(padCoeffs n e.bits).reverse,e.rhs⟩

theorem reverseRowDeficit (e : Equation) (x : List Bool) :
    deficit (reverseRow x.length e) x.reverse = deficit e x := by
  unfold deficit reverseRow
  rw [dotReverseAligned _ _ (padCoeffsLength _ _),padCoeffsDot]

theorem reverseSystemHolds (rows : System) (x : List Bool) :
    holds (rows.map (reverseRow x.length)) x.reverse = holds rows x := by
  simp only [holds,List.all_map]
  congr 1
  funext e
  exact congrArg Bool.not (reverseRowDeficit e x)

def stagePlan (n unknown : Nat) (rows : System) : Summary :=
  project unknown ⟨0,rows.map (reverseRow n)⟩

/-- The same fixed level plan is valid for all assignments of the fixed;
    no past value is baked into the symbolic rows. -/
theorem stagePlanPoints (rows : System) (fixed suffix : List Bool) :
    holds ((rows.map (reverseRow (fixed.length + suffix.length)))) (suffix.reverse ++ fixed.reverse) =
      holds rows (fixed ++ suffix) := by
  simpa only [List.length_append,List.reverse_append] using reverseSystemHolds rows (fixed++suffix)

private theorem cubeReversePerm (n : Nat) :
    ∀ (f : List Bool → Bool), tally (fun x => f x.reverse) (cube n) = tally f (cube n) := by
  -- Both collections contain each length-n Boolean word exactly once.
  intro f
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    -- Use the cube ordered by its last, instead of its first, bit.
    rw [cube,tallyAppend,tallyMap,tallyMap]
    simp only [List.reverse_cons]
    rw [ih (fun x => f (x ++ [false])),ih (fun x => f (x ++ [true]))]
    have tailSplit (n : Nat) (f : List Bool → Bool) :
        tally (fun x => f (x ++ [false])) (cube n) +
          tally (fun x => f (x ++ [true])) (cube n) = tally f (cube (n+1)) := by
      induction n generalizing f with
      | zero => simp [cube,tally,tallyAppend,tallyMap]
      | succ n ih =>
        have eq : cube (n+1) = (cube n).map (false :: ·) ++ (cube n).map (true :: ·) := rfl
        simp only [eq,tallyAppend,tallyMap,List.cons_append]
        have left := ih (fun x => f (false::x))
        have right := ih (fun x => f (true::x))
        rw [cube,tallyAppend,tallyMap,tallyMap]
        omega
    exact tailSplit n f

theorem stagePlanCount (rows : System) (fixed : List Bool) (unknown : Nat) :
    let stage := stagePlan (fixed.length + unknown) unknown rows
    2^stage.free * digit (holds stage.rows fixed.reverse) =
      tally (fun s => holds rows (fixed ++ s)) (cube unknown) := by
  dsimp only [stagePlan]
  rw [← symbolicPrefix]
  unfold symbolicVolume
  let G := fun s : List Bool => holds rows (fixed ++ s)
  rw [← cubeReversePerm unknown G]
  change tally (fun x => holds (List.map (reverseRow (fixed.length+unknown)) rows)
    (x ++ fixed.reverse)) (cube unknown) = tally (fun x => G x.reverse) (cube unknown)
  have congrOn (xs : List (List Bool)) (f g : List Bool → Bool)
      (agree : ∀ x ∈ xs, f x = g x) : tally f xs = tally g xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [tally,tally,agree x (by simp),ih (fun z hz => agree z (by simp [hz]))]
  apply congrOn
  intro x hx
  have hl := (memCube unknown x).mp hx
  rw [← hl]
  simpa only [List.reverse_reverse,List.length_reverse,G] using
    stagePlanPoints rows fixed x.reverse

/-- A split has either one shared bit with a one-place weight shift or two
    switched bits with unchanged weight. The same selected child works for
    every row before performing any sum. -/
theorem stagePlanStep (s : Summary) (prefixRev : List Bool) :
    match pivot s.rows with
    | none =>
      (advance s).free = s.free+1 ∧
        (∀ b, holds s.rows (b::prefixRev) = holds (advance s).rows prefixRev)
    | some p =>
      (advance s).free = s.free ∧
        (∀ b, holds s.rows (b::prefixRev) =
          (holds (advance s).rows prefixRev && (b == residual p prefixRev))) := by
  cases hp : pivot s.rows with
  | none =>
    refine ⟨by simp [advance,hp],?_⟩
    intro b
    have h := (holdsAfter s.rows [false] prefixRev).symm
    change holds s.rows (false::prefixRev) = holds _ prefixRev at h
    cases b with
    | false => simpa [advance,hp,conditioned] using h
    | true => exact (noPivotSame s.rows hp prefixRev).symm.trans (by simpa [advance,hp,conditioned] using h)
  | some p =>
    refine ⟨by simp [advance,hp],?_⟩
    intro b
    apply Bool.eq_iff_iff.mpr
    have h := pivotExtension s.rows p hp b prefixRev
    simpa [advance,hp,Bool.and_eq_true,and_comm] using h

theorem activeWidthRegression :
    (reverseRow 3 ⟨[true],false⟩).bits = [false,false,true] ∧
    (reverseRow 2 ⟨[false,true,true],true⟩).bits = [true,false] := by decide

end HittingXor.Affine
