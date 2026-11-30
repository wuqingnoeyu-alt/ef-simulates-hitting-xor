import HittingXor.AffineCount

namespace HittingXor.Affine

/-- Eliminate the unknown coordinates while leaving the fixed suffix
    symbolic. In reversed variable order this fixed suffix is the original prefix. -/
structure Summary where
  free : Nat
  rows : System

def advance (s : Summary) : Summary :=
  match pivot s.rows with
  | none => ⟨s.free+1, s.rows.map (fun e => restrict e false)⟩
  | some p => ⟨s.free, s.rows.map (eliminate p)⟩

def project : Nat → Summary → Summary
  | 0, s => s
  | n+1, s => project n (advance s)

theorem advanceAtBoundary (n : Nat) (s : Summary) :
    project (n+1) s = advance (project n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change project (n+1) (advance s) = advance (project n (advance s))
    exact ih _

private theorem countPivot (rs : System) (p : Equation) (hp : pivot rs = some p)
    (x : List Bool) :
    digit (holds rs (false :: x)) + digit (holds rs (true :: x)) =
      digit (holds (rs.map (eliminate p)) x) := by
  have h0 := pivotExtension rs p hp false x
  have h1 := pivotExtension rs p hp true x
  cases hb : residual p x <;> cases e : holds (rs.map (eliminate p)) x <;>
    cases a : holds rs (false :: x) <;> cases b : holds rs (true :: x) <;>
    simp_all [digit]

def symbolicVolume (rs : System) (n : Nat) (fixed : List Bool) : Nat :=
  tally (fun x => holds rs (x ++ fixed)) (cube n)

/-- Projected row system and shift are chosen without inspecting fixed bits.
    This statement covers every one of their assignments. -/
theorem symbolicVolumeCorrect (n : Nat) (s : Summary) (fixed : List Bool) :
    2^s.free * symbolicVolume s.rows n fixed =
      2^(project n s).free * digit (holds (project n s).rows fixed) := by
  induction n generalizing s with
  | zero => simp [project, symbolicVolume, cube, tally]
  | succ n ih =>
    unfold symbolicVolume
    simp only [cube, tallyAppend, tallyMap, List.cons_append, project]
    cases hp : pivot s.rows with
    | none =>
      let rs' := s.rows.map (fun e => restrict e false)
      have a (x : List Bool) : holds s.rows (false :: (x ++ fixed)) =
          holds rs' (x ++ fixed) := (holdsAfter s.rows [false] (x ++ fixed)).symm
      have b (x : List Bool) : holds s.rows (true :: (x ++ fixed)) =
          holds rs' (x ++ fixed) := (noPivotSame s.rows hp (x ++ fixed)).symm.trans (a x)
      rw [funext a, funext b, ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ]
      have h := ih (advance s)
      simpa [advance, hp, symbolicVolume, rs'] using h
    | some p =>
      have h := tallyPointwise (cube n)
        (fun x => holds s.rows (false :: (x ++ fixed)))
        (fun x => holds s.rows (true :: (x ++ fixed)))
        (fun x => holds (s.rows.map (eliminate p)) (x ++ fixed))
        (fun x => countPivot s.rows p hp (x ++ fixed))
      rw [h]
      have last := ih (advance s)
      simpa [advance, hp, symbolicVolume] using last

/-- A symbolic prefix count is one fixed power of two times a parity-mask bit. -/
theorem symbolicPrefix (n : Nat) (rs : System) (fixed : List Bool) :
    symbolicVolume rs n fixed =
      2^(project n ⟨0,rs⟩).free * digit (holds (project n ⟨0,rs⟩).rows fixed) := by
  have e := symbolicVolumeCorrect n ⟨0,rs⟩ fixed
  simpa using e

/-- Projection neither introduces rows nor more than one free bit per step. -/
theorem projectionSize (n : Nat) (s : Summary) :
    (project n s).rows.length = s.rows.length ∧
      (project n s).free ≤ s.free + n := by
  induction n generalizing s with
  | zero => simp [project]
  | succ n ih =>
    have e := ih (advance s)
    cases hp : pivot s.rows with
    | none =>
      simp [advance, hp] at e
      simp only [project, advance, hp]
      have h : (project n ⟨s.free + 1,s.rows.map (fun e => restrict e false)⟩).free ≤
          s.free + (n+1) := by omega
      exact ⟨e.1,h⟩
    | some p =>
      simp [advance, hp] at e
      simp only [project, advance, hp]
      constructor
      · exact e.1
      · have h : (project n ⟨s.free,s.rows.map (eliminate p)⟩).free ≤ s.free + (n+1) := by omega
        exact h

end HittingXor.Affine
