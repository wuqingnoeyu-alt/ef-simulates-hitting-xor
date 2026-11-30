import HittingXor.CertificateProof

namespace HittingXor.ER

private theorem mono {L a c d t e : Nat}
    (h : a ≤ c * L^d) (base : 0 < L) (coef : c ≤ t) (degree : d ≤ e) :
    a ≤ t * L^e :=
  Nat.le_trans h (Nat.mul_le_mul coef (Nat.pow_le_pow_right base degree))

private theorem monomialMul {L a b c d e f : Nat}
    (ha : a ≤ c * L^d) (hb : b ≤ e * L^f) :
    a*b ≤ (c*e)*L^(d+f) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul ha hb) (by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.le_refl])

private theorem monomialAdd {L a b c d e : Nat}
    (ha : a ≤ c * L^d) (hb : b ≤ e * L^d) :
    a+b ≤ (c+e)*L^d := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

private theorem liftConst (L c : Nat) : c ≤ c*L^0 := by simp

-- Bounds in this file deliberately round up constants and sometimes degrees.
-- Only the number of repeated layers may grow with input width; each
-- recurrence below is bounded separately by one fixed per-layer charge.

private theorem sumBound {α : Type} (f : α → Nat) (xs : List α) (B : Nat)
    (bound : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (bound x (List.mem_cons_self ..))
      (ih (fun t ht => bound t (List.mem_cons_of_mem _ ht)))) (by omega)

private theorem advanceRowLength (s : Affine.Summary) : (Affine.advance s).rows.length = s.rows.length := by
  unfold Affine.advance
  split <;> simp

private theorem projectRowLength (n : Nat) (s : Affine.Summary) :
    (Affine.project n s).rows.length = s.rows.length := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => change (Affine.project n (Affine.advance s)).rows.length = _
                 rw [ih,advanceRowLength]

theorem stagePlanRowLength (n j : Nat) (a : Affine.System) :
    (Affine.stagePlan n j a).rows.length = a.length := by
  simp [Affine.stagePlan,projectRowLength]

private theorem singletonCap (s : Affine.Summary) :
    rectangleCap [(Affine.advance s).rows] = max s.rows.length 1 := by
  change max (Affine.advance s).rows.length 1 = _
  rw [advanceRowLength]

private theorem rowsBound {flats : List Affine.System} {n j : Nat} {s : Affine.Summary}
    (h : s ∈ flats.map (Affine.stagePlan n j)) :
    s.rows.length ≤ rectangleCap flats := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  rw [stagePlanRowLength]
  exact rectangleCapBound flats a ha

private theorem wordWidthBound {L n k : Nat} (pos : 0 < L) (hn : n ≤ L) (hk : k ≤ L) :
    stageWordWidth n k ≤ 3*L := by unfold stageWordWidth; omega

private theorem mulSuccAdd {u a b C : Nat} (ha : a ≤ C) (hb : b ≤ u*C) :
    a+b ≤ (u+1)*C := by rw [Nat.add_mul]; simp only [Nat.one_mul]; omega

private theorem decWidth (w : Nat) : w-1 ≤ w := Nat.sub_le ..

private theorem sourceTermGatesBound {L d w : Nat} (s : Affine.Summary)
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L) (hr : s.rows.length ≤ L) :
    sourceTermGates d w s ≤ 64*L^2 := by
  have hrow : (if (Affine.pivot s.rows).isSome then 3*s.rows.length
      else rectangleCap [(Affine.advance s).rows]) ≤ 3*L := by
    cases hp : Affine.pivot s.rows
    · simp only [hp,Option.isSome,if_false,singletonCap]
      exact Nat.max_le.mpr ⟨by omega,by omega⟩
    · simp [hp]; omega
  unfold sourceTermGates
  let r := if (Affine.pivot s.rows).isSome then 3*s.rows.length
      else rectangleCap [(Affine.advance s).rows]
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hr : r ≤ 3*L^1 := by simpa using hrow
  have hw : w ≤ 3*L^1 := by simpa using hw
  have prod : d*(5*r) ≤ 15*L^2 := monomialMul hd (monomialMul (liftConst L 5) hr)
  have lin : 11*w ≤ 33*L^2 := mono (monomialMul (liftConst L 11) hw) pos (by decide) (by decide)
  exact mono (monomialAdd (monomialAdd prod (mono hr pos (Nat.le_refl _) (show 1 ≤ 2 by decide))) lin)
    pos (show 51 ≤ 64 by decide) (show 2 ≤ 2 by decide)





private theorem sourceTermCostBound {L d w : Nat} (s : Affine.Summary)
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L) (hr : s.rows.length ≤ L) :
    sourceTermCost d w s ≤ 2097152*L^3 := by
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hw : w ≤ 3*L^1 := by simpa using hw
  cases hp : Affine.pivot s.rows
  · simp only [sourceTermCost,hp,singletonCap]
    let cap := max s.rows.length 1
    have hcap : cap ≤ 1*L^1 := by
      simpa [cap] using (Nat.max_le.mpr ⟨hr,Nat.succ_le_of_lt pos⟩ : max s.rows.length 1 ≤ L)
    have total : ((((((d*(5*cap))+cap)+(cap*(cap+1)))+(11*w))+((2*w)*(((77*w)+21)*4)))+(2*w)) ≤ 6095*L^2 :=
      (monomialAdd (c := 6089) (e := 6) (d := 2) (monomialAdd (c := 41) (e := 6048) (d := 2) (monomialAdd (c
      := 8) (e := 33) (d := 2) (monomialAdd (c := 6) (e := 2) (d := 2) (monomialAdd (c := 5) (e := 1) (d := 2)
      (monomialMul (c := 1) (d := 1) (e := 5) (f := 1) hd (monomialMul (c := 5) (d := 0) (e := 1) (f := 1)
      (liftConst L 5) hcap)) (mono hcap pos (Nat.le_refl _) (show 1 ≤ 2 by decide))) (monomialMul (c := 1) (d
      := 1) (e := 2) (f := 1) hcap (monomialAdd (c := 1) (e := 1) (d := 1) hcap (mono (liftConst L 1) pos
      (Nat.le_refl _) (show 0 ≤ 1 by decide))))) (mono (monomialMul (c := 11) (d := 0) (e := 3) (f := 1)
      (liftConst L 11) hw) pos (Nat.le_refl _) (show 1 ≤ 2 by decide))) (monomialMul (c := 6) (d := 1) (e :=
      1008) (f := 1) (monomialMul (c := 2) (d := 0) (e := 3) (f := 1) (liftConst L 2) hw) (monomialMul (c :=
      252) (d := 1) (e := 4) (f := 0) (monomialAdd (c := 231) (e := 21) (d := 1) (monomialMul (c := 77) (d :=
      0) (e := 3) (f := 1) (liftConst L 77) hw) (mono (liftConst L 21) pos (Nat.le_refl _) (show 0 ≤ 1 by
      decide))) (liftConst L 4)))) (mono (monomialMul (c := 2) (d := 0) (e := 3) (f := 1) (liftConst L 2) hw)
      pos (Nat.le_refl _) (show 1 ≤ 2 by decide)))
    exact mono total pos (by decide) (by decide)
  · simp only [sourceTermCost,hp]
    let k := s.rows.length
    have hk : k ≤ 1*L^1 := by simpa [k] using hr
    have total :
      ((((((((((d*(5*(3*k)))+(3*k))+(8*((2*k)+1)))+(d*(((2*k)+1)*(128*((35*(3*k))+21)))))+(3*(k*(k+1))))+(110*k))+28)+(11*w))+((2*w)*(((77*w)+21)*16)))+(2*w))
      ≤ 72801*L^3 := (monomialAdd (c := 72795) (e := 6) (d := 3) (monomialAdd (c := 48603) (e := 24192) (d :=
      3) (monomialAdd (c := 48570) (e := 33) (d := 3) (monomialAdd (c := 48542) (e := 28) (d := 3)
      (monomialAdd (c := 48432) (e := 110) (d := 3) (monomialAdd (c := 48426) (e := 6) (d := 3) (monomialAdd
      (c := 42) (e := 48384) (d := 3) (mono (monomialAdd (c := 18) (e := 24) (d := 2) (monomialAdd (c := 15)
      (e := 3) (d := 2) (monomialMul (c := 1) (d := 1) (e := 15) (f := 1) hd (monomialMul (c := 5) (d := 0) (e
      := 3) (f := 1) (liftConst L 5) (monomialMul (c := 3) (d := 0) (e := 1) (f := 1) (liftConst L 3) hk)))
      (mono (monomialMul (c := 3) (d := 0) (e := 1) (f := 1) (liftConst L 3) hk) pos (Nat.le_refl _) (show 1 ≤
      2 by decide))) (mono (monomialMul (c := 8) (d := 0) (e := 3) (f := 1) (liftConst L 8) (monomialAdd (c :=
      2) (e := 1) (d := 1) (monomialMul (c := 2) (d := 0) (e := 1) (f := 1) (liftConst L 2) hk) (mono
      (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 1 by decide)))) pos (Nat.le_refl _) (show 1 ≤ 2 by
      decide))) pos (Nat.le_refl _) (show 2 ≤ 3 by decide)) (monomialMul (c := 1) (d := 1) (e := 48384) (f :=
      2) hd (monomialMul (c := 3) (d := 1) (e := 16128) (f := 1) (monomialAdd (c := 2) (e := 1) (d := 1)
      (monomialMul (c := 2) (d := 0) (e := 1) (f := 1) (liftConst L 2) hk) (mono (liftConst L 1) pos
      (Nat.le_refl _) (show 0 ≤ 1 by decide))) (monomialMul (c := 128) (d := 0) (e := 126) (f := 1) (liftConst
      L 128) (monomialAdd (c := 105) (e := 21) (d := 1) (monomialMul (c := 35) (d := 0) (e := 3) (f := 1)
      (liftConst L 35) (monomialMul (c := 3) (d := 0) (e := 1) (f := 1) (liftConst L 3) hk)) (mono (liftConst
      L 21) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))))))) (mono (monomialMul (c := 3) (d := 0) (e := 2) (f
      := 2) (liftConst L 3) (monomialMul (c := 1) (d := 1) (e := 2) (f := 1) hk (monomialAdd (c := 1) (e := 1)
      (d := 1) hk (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))))) pos (Nat.le_refl _)
      (show 2 ≤ 3 by decide))) (mono (monomialMul (c := 110) (d := 0) (e := 1) (f := 1) (liftConst L 110) hk)
      pos (Nat.le_refl _) (show 1 ≤ 3 by decide))) (mono (liftConst L 28) pos (Nat.le_refl _) (show 0 ≤ 3 by
      decide))) (mono (monomialMul (c := 11) (d := 0) (e := 3) (f := 1) (liftConst L 11) hw) pos (Nat.le_refl
      _) (show 1 ≤ 3 by decide))) (mono (monomialMul (c := 6) (d := 1) (e := 4032) (f := 1) (monomialMul (c :=
      2) (d := 0) (e := 3) (f := 1) (liftConst L 2) hw) (monomialMul (c := 252) (d := 1) (e := 16) (f := 0)
      (monomialAdd (c := 231) (e := 21) (d := 1) (monomialMul (c := 77) (d := 0) (e := 3) (f := 1) (liftConst
      L 77) hw) (mono (liftConst L 21) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))) (liftConst L 16))) pos
      (Nat.le_refl _) (show 2 ≤ 3 by decide))) (mono (monomialMul (c := 2) (d := 0) (e := 3) (f := 1)
      (liftConst L 2) hw) pos (Nat.le_refl _) (show 1 ≤ 3 by decide)))
    exact mono total pos (by decide) (by decide)

private theorem sourceGatesSumBound {L n j d w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L)
    (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    ((flats.map (Affine.stagePlan n j)).map (sourceTermGates d w)).sum ≤ 64*L^3 := by
  have s := sumBound (sourceTermGates d w) (flats.map (Affine.stagePlan n j)) (64*L^2)
    (fun r hr => sourceTermGatesBound r pos hd hw (Nat.le_trans (rowsBound hr) hc))
  rw [List.length_map] at s
  have hk : flats.length ≤ 1*L^1 := by simpa using hk
  exact Nat.le_trans s (monomialMul hk (Nat.le_refl (64*L^2)))

private theorem sourceStepsSumBound {L n j d w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L)
    (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    ((flats.map (Affine.stagePlan n j)).map (sourceTermCost d w)).sum ≤ 2097152*L^4 := by
  have s := sumBound (sourceTermCost d w) (flats.map (Affine.stagePlan n j)) (2097152*L^3)
    (fun r hr => sourceTermCostBound r pos hd hw (Nat.le_trans (rowsBound hr) hc))
  rw [List.length_map] at s
  have hk : flats.length ≤ 1*L^1 := by simpa using hk
  exact Nat.le_trans s (monomialMul hk (Nat.le_refl (2097152*L^3)))

private theorem capAdjacentBound {L n j d w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L)
    (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    capAdjacentCost (flats.map (Affine.stagePlan n j)) d w ≤ 1048576*L^3 := by
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hw : w ≤ 3*L^1 := by simpa using hw
  have hterm (s : Affine.Summary) (hs : s ∈ flats.map (Affine.stagePlan n j)) :
      5+s.rows.length*(112+parityGuardCost [(0,false)]*d) ≤ 4096*L^2 := by
    have hr : s.rows.length ≤ 1*L^1 := by simpa using Nat.le_trans (rowsBound hs) hc
    change 5+s.rows.length*(112+2405*d) ≤ 4096*L^2
    have total : (5+(s.rows.length*(112+(2405*d)))) ≤ 2522*L^2 := (monomialAdd (c := 5) (e := 2517) (d := 2)
      (mono (liftConst L 5) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)) (monomialMul (c := 1) (d := 1) (e :=
      2517) (f := 1) hr (monomialAdd (c := 112) (e := 2405) (d := 1) (mono (liftConst L 112) pos (Nat.le_refl
      _) (show 0 ≤ 1 by decide)) (monomialMul (c := 2405) (d := 0) (e := 1) (f := 1) (liftConst L 2405) hd))))
    exact mono total pos (by decide) (by decide)
  have s := sumBound _ _ _ hterm
  rw [List.length_map] at s
  unfold capAdjacentCost
  rw [List.length_map]
  have hk : flats.length ≤ 1*L^1 := by simpa using hk
  have hs : ((flats.map (Affine.stagePlan n j)).map
      (fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*d))).sum ≤ 4096*L^3 :=
    Nat.le_trans s (monomialMul hk (Nat.le_refl (4096*L^2)))
  change _ + 5291*(flats.length*w)+2+3367*w ≤ _

  have total : (((((flats.map (Affine.stagePlan n j)).map (fun s => 5+s.rows.length*(112+parityGuardCost
    [(0,false)]*d))).sum+(5291*(flats.length*w)))+2)+(3367*w)) ≤ 30072*L^3 := (monomialAdd (c := 19971) (e :=
    10101) (d := 3) (monomialAdd (c := 19969) (e := 2) (d := 3) (monomialAdd (c := 4096) (e := 15873) (d := 3)
    hs (mono (monomialMul (c := 5291) (d := 0) (e := 3) (f := 2) (liftConst L 5291) (monomialMul (c := 1) (d
    := 1) (e := 3) (f := 1) hk hw)) pos (Nat.le_refl _) (show 2 ≤ 3 by decide))) (mono (liftConst L 2) pos
    (Nat.le_refl _) (show 0 ≤ 3 by decide))) (mono (monomialMul (c := 3367) (d := 0) (e := 3) (f := 1)
    (liftConst L 3367) hw) pos (Nat.le_refl _) (show 1 ≤ 3 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem pairOnlyArenaBound {L d k cap : Nat} (pos : 0 < L) (hd : d ≤ L)
    (hk : k ≤ L) (hcap : cap ≤ L) : pairOnlyArena d k cap ≤ 18*L^5 := by
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hcap
  have hq : (flatPairs k).length ≤ 1*L^2 := Nat.le_trans (flatPairsLength k) (monomialMul hk hk)
  unfold pairOnlyArena
  have total : ((2+(d*(5*((k*cap)+((flatPairs k).length*((k*cap)+1))))))+(k*cap)) ≤ 18*L^5 := (monomialAdd (c
    := 17) (e := 1) (d := 5) (monomialAdd (c := 2) (e := 15) (d := 5) (mono (liftConst L 2) pos (Nat.le_refl
    _) (show 0 ≤ 5 by decide)) (monomialMul (c := 1) (d := 1) (e := 15) (f := 4) hd (monomialMul (c := 5) (d
    := 0) (e := 3) (f := 4) (liftConst L 5) (monomialAdd (c := 1) (e := 2) (d := 4) (mono (monomialMul (c :=
    1) (d := 1) (e := 1) (f := 1) hk hcap) pos (Nat.le_refl _) (show 2 ≤ 4 by decide)) (monomialMul (c := 1)
    (d := 2) (e := 2) (f := 2) hq (monomialAdd (c := 1) (e := 1) (d := 2) (monomialMul (c := 1) (d := 1) (e :=
    1) (f := 1) hk hcap) (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)))))))) (mono
    (monomialMul (c := 1) (d := 1) (e := 1) (f := 1) hk hcap) pos (Nat.le_refl _) (show 2 ≤ 5 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem pairOnlyCostBound {L d k cap : Nat} (pos : 0 < L) (hd : d ≤ L)
    (hk : k ≤ L) (hcap : cap ≤ L) : pairOnlyCost d k cap ≤ 131072*L^9 := by
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hcap
  have hq : (flatPairs k).length ≤ 1*L^2 := Nat.le_trans (flatPairsLength k) (monomialMul hk hk)
  unfold pairOnlyCost
  have total : ((4+((d*(5*((k*cap)+((flatPairs k).length*((k*cap)+1)))))+(k*cap)))+((((8*((flatPairs
    k).length*((k*cap)+2)))+(d*(((flatPairs k).length*((k*cap)+2))*(128*((35*((k*cap)+((flatPairs
    k).length*((k*cap)+1))))+21)))))+(k*(cap*(cap+1))))+((flatPairs k).length*((25*(k*cap))+2)))) ≤ 48457*L^9
    := (monomialAdd (c := 20) (e := 48437) (d := 9) (mono (monomialAdd (c := 4) (e := 16) (d := 5) (mono
    (liftConst L 4) pos (Nat.le_refl _) (show 0 ≤ 5 by decide)) (monomialAdd (c := 15) (e := 1) (d := 5)
    (monomialMul (c := 1) (d := 1) (e := 15) (f := 4) hd (monomialMul (c := 5) (d := 0) (e := 3) (f := 4)
    (liftConst L 5) (monomialAdd (c := 1) (e := 2) (d := 4) (mono (monomialMul (c := 1) (d := 1) (e := 1) (f
    := 1) hk hcap) pos (Nat.le_refl _) (show 2 ≤ 4 by decide)) (monomialMul (c := 1) (d := 2) (e := 2) (f :=
    2) hq (monomialAdd (c := 1) (e := 1) (d := 2) (monomialMul (c := 1) (d := 1) (e := 1) (f := 1) hk hcap)
    (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 2 by decide))))))) (mono (monomialMul (c := 1) (d :=
    1) (e := 1) (f := 1) hk hcap) pos (Nat.le_refl _) (show 2 ≤ 5 by decide)))) pos (Nat.le_refl _) (show 5 ≤
    9 by decide)) (monomialAdd (c := 48410) (e := 27) (d := 9) (monomialAdd (c := 48408) (e := 2) (d := 9)
    (monomialAdd (c := 24) (e := 48384) (d := 9) (mono (monomialMul (c := 8) (d := 0) (e := 3) (f := 4)
    (liftConst L 8) (monomialMul (c := 1) (d := 2) (e := 3) (f := 2) hq (monomialAdd (c := 1) (e := 2) (d :=
    2) (monomialMul (c := 1) (d := 1) (e := 1) (f := 1) hk hcap) (mono (liftConst L 2) pos (Nat.le_refl _)
    (show 0 ≤ 2 by decide))))) pos (Nat.le_refl _) (show 4 ≤ 9 by decide)) (monomialMul (c := 1) (d := 1) (e
    := 48384) (f := 8) hd (monomialMul (c := 3) (d := 4) (e := 16128) (f := 4) (monomialMul (c := 1) (d := 2)
    (e := 3) (f := 2) hq (monomialAdd (c := 1) (e := 2) (d := 2) (monomialMul (c := 1) (d := 1) (e := 1) (f :=
    1) hk hcap) (mono (liftConst L 2) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)))) (monomialMul (c := 128) (d
    := 0) (e := 126) (f := 4) (liftConst L 128) (monomialAdd (c := 105) (e := 21) (d := 4) (monomialMul (c :=
    35) (d := 0) (e := 3) (f := 4) (liftConst L 35) (monomialAdd (c := 1) (e := 2) (d := 4) (mono (monomialMul
    (c := 1) (d := 1) (e := 1) (f := 1) hk hcap) pos (Nat.le_refl _) (show 2 ≤ 4 by decide)) (monomialMul (c
    := 1) (d := 2) (e := 2) (f := 2) hq (monomialAdd (c := 1) (e := 1) (d := 2) (monomialMul (c := 1) (d := 1)
    (e := 1) (f := 1) hk hcap) (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)))))) (mono
    (liftConst L 21) pos (Nat.le_refl _) (show 0 ≤ 4 by decide))))))) (mono (monomialMul (c := 1) (d := 1) (e
    := 2) (f := 2) hk (monomialMul (c := 1) (d := 1) (e := 2) (f := 1) hcap (monomialAdd (c := 1) (e := 1) (d
    := 1) hcap (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))))) pos (Nat.le_refl _) (show
    3 ≤ 9 by decide))) (mono (monomialMul (c := 1) (d := 2) (e := 27) (f := 2) hq (monomialAdd (c := 25) (e :=
    2) (d := 2) (monomialMul (c := 25) (d := 0) (e := 1) (f := 2) (liftConst L 25) (monomialMul (c := 1) (d :=
    1) (e := 1) (f := 1) hk hcap)) (mono (liftConst L 2) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)))) pos
    (Nat.le_refl _) (show 4 ≤ 9 by decide))))
  exact mono total pos (by decide) (by decide)

private theorem leafReplayBound {L d k cap w : Nat} (pos : 0 < L) (hd : d ≤ L)
    (hk : k ≤ L) (hcap : cap ≤ L) (hw : w ≤ 3*L) :
    leafReplayCost d k cap w ≤ 262144*L^9 := by
  have hp := pairOnlyCostBound pos hd hk hcap
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hcap
  have hw : w-1 ≤ 3*L^1 := by simpa using Nat.le_trans (decWidth w) hw
  change pairOnlyCost d k cap + k*(9+cap*(1925*d+46)) +
    14*k*k+(504+112*(w-1))*k+150+80*(w-1) ≤ _

  have total : (((((pairOnlyCost d k
    cap+(k*(9+(cap*((1925*d)+46)))))+((14*k)*k))+((504+(112*(w-1)))*k))+150)+(80*(w-1))) ≤ 134296*L^9 :=
    (monomialAdd (c := 134056) (e := 240) (d := 9) (monomialAdd (c := 133906) (e := 150) (d := 9) (monomialAdd
    (c := 133066) (e := 840) (d := 9) (monomialAdd (c := 133052) (e := 14) (d := 9) (monomialAdd (c := 131072)
    (e := 1980) (d := 9) hp (mono (monomialMul (c := 1) (d := 1) (e := 1980) (f := 2) hk (monomialAdd (c := 9)
    (e := 1971) (d := 2) (mono (liftConst L 9) pos (Nat.le_refl _) (show 0 ≤ 2 by decide)) (monomialMul (c :=
    1) (d := 1) (e := 1971) (f := 1) hcap (monomialAdd (c := 1925) (e := 46) (d := 1) (monomialMul (c := 1925)
    (d := 0) (e := 1) (f := 1) (liftConst L 1925) hd) (mono (liftConst L 46) pos (Nat.le_refl _) (show 0 ≤ 1
    by decide)))))) pos (Nat.le_refl _) (show 3 ≤ 9 by decide))) (mono (monomialMul (c := 14) (d := 1) (e :=
    1) (f := 1) (monomialMul (c := 14) (d := 0) (e := 1) (f := 1) (liftConst L 14) hk) hk) pos (Nat.le_refl _)
    (show 2 ≤ 9 by decide))) (mono (monomialMul (c := 840) (d := 1) (e := 1) (f := 1) (monomialAdd (c := 504)
    (e := 336) (d := 1) (mono (liftConst L 504) pos (Nat.le_refl _) (show 0 ≤ 1 by decide)) (monomialMul (c :=
    112) (d := 0) (e := 3) (f := 1) (liftConst L 112) hw)) hk) pos (Nat.le_refl _) (show 2 ≤ 9 by decide)))
    (mono (liftConst L 150) pos (Nat.le_refl _) (show 0 ≤ 9 by decide))) (mono (monomialMul (c := 80) (d := 0)
    (e := 3) (f := 1) (liftConst L 80) hw) pos (Nat.le_refl _) (show 1 ≤ 9 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem terminalCoverBound {L d k cap w : Nat} (pos : 0 < L) (hd : d ≤ L)
    (hk : k ≤ L) (hcap : cap ≤ L) (hw : w ≤ 3*L) :
    terminalCoverCost d k cap w ≤ 1048576*L^9 := by
  have hp := leafReplayBound pos hd hk hcap hw
  have hd : d ≤ 1*L^1 := by simpa using hd
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hcap
  have hw : w ≤ 3*L^1 := by simpa using hw
  change 2*leafReplayCost d k cap w+4052*w+2*(k*(5+cap*(112+2405*d)))+8*k+14 ≤ _

  have total : (((((2*leafReplayCost d k cap w)+(4052*w))+(2*(k*(5+(cap*(112+(2405*d)))))))+(8*k))+14) ≤
    541510*L^9 := (monomialAdd (c := 541496) (e := 14) (d := 9) (monomialAdd (c := 541488) (e := 8) (d := 9)
    (monomialAdd (c := 536444) (e := 5044) (d := 9) (monomialAdd (c := 524288) (e := 12156) (d := 9)
    (monomialMul (c := 2) (d := 0) (e := 262144) (f := 9) (liftConst L 2) hp) (mono (monomialMul (c := 4052)
    (d := 0) (e := 3) (f := 1) (liftConst L 4052) hw) pos (Nat.le_refl _) (show 1 ≤ 9 by decide))) (mono
    (monomialMul (c := 2) (d := 0) (e := 2522) (f := 3) (liftConst L 2) (monomialMul (c := 1) (d := 1) (e :=
    2522) (f := 2) hk (monomialAdd (c := 5) (e := 2517) (d := 2) (mono (liftConst L 5) pos (Nat.le_refl _)
    (show 0 ≤ 2 by decide)) (monomialMul (c := 1) (d := 1) (e := 2517) (f := 1) hcap (monomialAdd (c := 112)
    (e := 2405) (d := 1) (mono (liftConst L 112) pos (Nat.le_refl _) (show 0 ≤ 1 by decide)) (monomialMul (c
    := 2405) (d := 0) (e := 1) (f := 1) (liftConst L 2405) hd)))))) pos (Nat.le_refl _) (show 3 ≤ 9 by
    decide))) (mono (monomialMul (c := 8) (d := 0) (e := 1) (f := 1) (liftConst L 8) hk) pos (Nat.le_refl _)
    (show 1 ≤ 9 by decide))) (mono (liftConst L 14) pos (Nat.le_refl _) (show 0 ≤ 9 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem sourceStepGatesBound {L n j d w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hd : d ≤ L) (hw : w ≤ 3*L)
    (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    1+((flats.map (Affine.stagePlan n j)).map (sourceTermGates d w)).sum+71*w+
      flats.length*(121*w) ≤ 1024*L^3 := by
  have hs := sourceGatesSumBound (n := n) (j := j) (flats := flats) pos hd hw hk hc
  have hk : flats.length ≤ 1*L^1 := by simpa using hk
  have hw : w ≤ 3*L^1 := by simpa using hw
  have total : (((1+((flats.map (Affine.stagePlan n j)).map (sourceTermGates d
    w)).sum)+(71*w))+(flats.length*(121*w))) ≤ 641*L^3 := (monomialAdd (c := 278) (e := 363) (d := 3)
    (monomialAdd (c := 65) (e := 213) (d := 3) (monomialAdd (c := 1) (e := 64) (d := 3) (mono (liftConst L 1)
    pos (Nat.le_refl _) (show 0 ≤ 3 by decide)) hs) (mono (monomialMul (c := 71) (d := 0) (e := 3) (f := 1)
    (liftConst L 71) hw) pos (Nat.le_refl _) (show 1 ≤ 3 by decide))) (mono (monomialMul (c := 1) (d := 1) (e
    := 363) (f := 1) hk (monomialMul (c := 121) (d := 0) (e := 3) (f := 1) (liftConst L 121) hw)) pos
    (Nat.le_refl _) (show 2 ≤ 3 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem sourceStepCostBound {L n j d w extra a : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hd : d+1 ≤ L) (hw : w ≤ 3*L)
    (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (he : extra ≤ 21020) (ha : a ≤ 213396859) :
    ((flats.map (Affine.stagePlan n j)).map (sourceTermCost (d+1) w)).sum+extra+
      a*w+flats.length*(256+522234460*w)+
      2*capAdjacentCost (flats.map (Affine.stagePlan n (j+1))) d w ≤ 4294967296*L^4 := by
  have hs := sourceStepsSumBound (n := n) (j := j) (flats := flats) pos hd hw hk hc
  have hb := capAdjacentBound (n := n) (j := j+1) (d := d) (flats := flats) pos (by omega) hw hk hc
  have hk : flats.length ≤ 1*L^1 := by simpa using hk
  have hw : w ≤ 3*L^1 := by simpa using hw
  have hextra : extra ≤ 21020*L^0 := by simpa using he
  have ha : a ≤ 213396859*L^0 := by simpa using ha
  have total : ((((((flats.map (Affine.stagePlan n j)).map (sourceTermCost (d+1)
    w)).sum+extra)+(a*w))+(flats.length*(256+(522234460*w))))+(2*capAdjacentCost (flats.map (Affine.stagePlan
    n (j+1))) d w)) ≤ 2211109537*L^4 := (monomialAdd (c := 2209012385) (e := 2097152) (d := 4) (monomialAdd (c
    := 642308749) (e := 1566703636) (d := 4) (monomialAdd (c := 2118172) (e := 640190577) (d := 4)
    (monomialAdd (c := 2097152) (e := 21020) (d := 4) hs (mono hextra pos (Nat.le_refl _) (show 0 ≤ 4 by
    decide))) (mono (monomialMul (c := 213396859) (d := 0) (e := 3) (f := 1) ha hw) pos (Nat.le_refl _) (show
    1 ≤ 4 by decide))) (mono (monomialMul (c := 1) (d := 1) (e := 1566703636) (f := 1) hk (monomialAdd (c :=
    256) (e := 1566703380) (d := 1) (mono (liftConst L 256) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))
    (monomialMul (c := 522234460) (d := 0) (e := 3) (f := 1) (liftConst L 522234460) hw))) pos (Nat.le_refl _)
    (show 2 ≤ 4 by decide))) (mono (monomialMul (c := 2) (d := 0) (e := 1048576) (f := 3) (liftConst L 2) hb)
    pos (Nat.le_refl _) (show 3 ≤ 4 by decide)))
  exact mono total pos (by decide) (by decide)

private theorem capAdaptiveArenaLinear {L n w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (u d : Nat) (span : d+u ≤ L) :
    capAdaptiveGates flats n w u d ≤ u*(1024*L^3) := by
  induction u generalizing d with
  | zero => simp [capAdaptiveGates]
  | succ u ih =>
    simp only [capAdaptiveGates,List.length_map]
    exact mulSuccAdd (sourceStepGatesBound pos (show d+1 ≤ L by omega) hw hk hc)
      (ih (d+1) (by omega))

private theorem capAdaptiveCostLinear {L n w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (u d : Nat) (span : d+u ≤ L) :
    capAdaptiveSteps flats n w u d ≤ u*(4294967296*L^4) := by
  induction u generalizing d with
  | zero => simp [capAdaptiveSteps]
  | succ u ih =>
    simp only [capAdaptiveSteps,List.length_map]
    have step := sourceStepCostBound (n := n) (j := u) (d := d) (extra := 21020)
      (a := 213392801) pos (by omega) hw hk hc (by decide) (by decide)
    have tail := ih (d+1) (by omega)
    have total := mulSuccAdd step tail
    omega

private theorem fixedBranchArenaBound {L n w d u : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (span : d+1+u ≤ L) :
    fixedBranchArena n w d u flats ≤ 4096*L^5 := by
  have step := sourceStepGatesBound (n := n) (j := u) (flats := flats) pos
    (show d+1 ≤ L by omega) hw hk hc
  have tail := capAdaptiveArenaLinear (n := n) pos hw hk hc u (d+1) span
  have leaf := pairOnlyArenaBound pos span hk hc
  unfold fixedBranchArena
  simp only [List.length_map]
  have hu : u ≤ 1*L^1 := by simpa using (show u ≤ L by omega)
  have htail : capAdaptiveGates flats n w u (d+1) ≤ 1024*L^5 :=
    mono (Nat.le_trans tail (monomialMul hu (Nat.le_refl (1024*L^3)))) pos
      (by decide) (by decide)
  have mid : 1024*L^3 ≤ 1024*L^5 :=
    mono (Nat.le_refl (1024*L^3)) pos (by decide) (by decide)
  omega

private theorem fixedBranchCostBound {L n w d u : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (span : d+1+u ≤ L) :
    fixedBranchCost n w d u flats ≤ 17179869184*L^9 := by
  have step := sourceStepCostBound (n := n) (j := u) (d := d) (flats := flats) (extra := 21000)
    (a := 213392801) pos (by omega) hw hk hc (by decide) (by decide)
  have tail := capAdaptiveCostLinear (n := n) pos hw hk hc u (d+1) span
  have leaf := leafReplayBound pos span hk hc hw
  have hu : u ≤ 1*L^1 := by simpa using (show u ≤ L by omega)
  have htail : capAdaptiveSteps flats n w u (d+1) ≤ 4294967296*L^9 :=
    mono (Nat.le_trans tail (monomialMul hu (Nat.le_refl (4294967296*L^4)))) pos
      (by decide) (by decide)
  have mid : 4294967296*L^4 ≤ 4294967296*L^9 :=
    mono (Nat.le_refl (4294967296*L^4)) pos (by decide) (by decide)
  unfold fixedBranchCost
  simp only [List.length_map]
  omega

private theorem nextArenaBound {L n w d u : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (span : d+1+u ≤ L) :
    saturateNextGates flats n w d u ≤ 16384*L^5 := by
  have branch := fixedBranchArenaBound (n := n) pos hw hk hc span
  have step := sourceStepGatesBound (n := n) (j := u) (flats := flats) pos
    (show d+1 ≤ L by omega) hw hk hc
  have mid : 1024*L^3 ≤ 1024*L^5 :=
    mono (Nat.le_refl (1024*L^3)) pos (by decide) (by decide)
  unfold saturateNextGates
  simp only [List.length_map]
  omega

private theorem nextCostBound {L n w d u : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (span : d+1+u ≤ L) :
    saturateNextSteps flats n w d u ≤ 68719476736*L^9 := by
  have branch := fixedBranchCostBound (n := n) pos hw hk hc span
  have step := sourceStepCostBound (n := n) (j := u) (d := d) (flats := flats) (extra := 21001)
    (a := 213396859) pos (by omega) hw hk hc (by decide) (by decide)
  have mid : 4294967296*L^4 ≤ 4294967296*L^9 :=
    mono (Nat.le_refl (4294967296*L^4)) pos (by decide) (by decide)
  unfold saturateNextSteps
  simp only [List.length_map]
  omega

private theorem originalArenaLinear {L n w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (u d : Nat) (span : d+u ≤ L) :
    originalRunGates flats n w u d ≤ u*(16384*L^5) := by
  induction u generalizing d with
  | zero => simp [originalRunGates]
  | succ u ih =>
    exact mulSuccAdd (nextArenaBound pos hw hk hc (show d+1+u ≤ L by omega))
      (ih (d+1) (by omega))

private theorem originalCostLinear {L n w : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hw : w ≤ 3*L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (u d : Nat) (span : d+u ≤ L) :
    originalRunSteps flats n w u d ≤ u*(68719476736*L^9) := by
  induction u generalizing d with
  | zero => simp [originalRunSteps]
  | succ u ih =>
    exact mulSuccAdd (nextCostBound pos hw hk hc (show d+1+u ≤ L by omega))
      (ih (d+1) (by omega))

/-- The verified source-backed original path needs at most a degree-six arena. -/
theorem certificateMainArenaPolynomial {L n : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hn : n ≤ L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    certificateMainArena flats n ≤ 32768*L^6 := by
  cases n with
  | zero => simp [certificateMainArena]
  | succ u =>
    let n := u+1
    let w := stageWordWidth n flats.length
    have hw : w ≤ 3*L := wordWidthBound pos hn hk
    have hu : u ≤ L := by omega
    have src := sourceStepGatesBound (n := n) (j := u) (flats := flats) pos (show 0 ≤ L by omega) hw hk hc
    have leaf := pairOnlyArenaBound pos hu hk hc
    have walk := originalArenaLinear (n := n) pos hw hk hc u 0 (by simpa using hu)
    have huM : u ≤ 1*L^1 := by simpa using hu
    have wm : originalRunGates flats n w u 0 ≤ 16384*L^6 :=
      Nat.le_trans walk (monomialMul huM (Nat.le_refl (16384*L^5)))
    have sf : 1024*L^3 ≤ 1024*L^6 := mono (Nat.le_refl (1024*L^3)) pos (by decide) (by decide)
    have lf : 18*L^5 ≤ 18*L^6 := mono (Nat.le_refl (18*L^5)) pos (by decide) (by decide)
    change ((flats.map (Affine.stagePlan n u)).map (sourceTermGates 0 w)).sum+71*w+
      flats.length*(121*w)+originalRunGates flats n w u 0+2*pairOnlyArena u flats.length (rectangleCap flats) ≤ _
    omega

/-- Both nested descents are charged to the actual source width, not an
    exponent depending on the input. The loose coefficient keeps the derivation simple. -/
theorem certificateMainCostPolynomial {L n : Nat} {flats : List Affine.System}
    (pos : 0 < L) (hn : n ≤ L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L) :
    certificateMainCost flats n ≤ 137438953472*L^10 := by
  cases n with
  | zero =>
    change 5+12*rectangleCap flats ≤ 137438953472*L^10
    have hl : L ≤ L^10 := by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ 10 by decide))
    omega
  | succ u =>
    let n := u+1
    let w := stageWordWidth n flats.length
    have hw : w ≤ 3*L := wordWidthBound pos hn hk
    have hu : u ≤ L := by omega
    have src := sourceStepsSumBound (n := n) (j := u) (flats := flats) pos (show 0 ≤ L by omega) hw hk hc
    have leaf := terminalCoverBound pos hu hk hc hw
    have walk := originalCostLinear (n := n) pos hw hk hc u 0 (by simpa using hu)
    have huM : u ≤ 1*L^1 := by simpa using hu
    have wk : originalRunSteps flats n w u 0 ≤ 68719476736*L^10 :=
      Nat.le_trans walk (monomialMul huM (Nat.le_refl (68719476736*L^9)))
    have root : (flats.map fun r => 4+12*(Affine.stagePlan n n r).rows.length).sum ≤ 16*L^2 := by
      have all := sumBound (fun r => 4+12*(Affine.stagePlan n n r).rows.length) flats (16*L)
        (fun r hr => by
          have m := Nat.le_trans (rectangleCapBound flats r hr) hc
          change 4+12*(Affine.stagePlan n n r).rows.length ≤ 16*L
          rw [stagePlanRowLength]
          omega)
      have kv : flats.length ≤ 1*L^1 := by simpa using hk
      exact Nat.le_trans all (monomialMul kv (show 16*L ≤ 16*L^1 by simp))
    have wk2 : w*flats.length ≤ 3*L^2 := by
      have kv : flats.length ≤ 1*L^1 := by simpa using hk
      have wv : w ≤ 3*L^1 := by simpa using hw
      exact monomialMul wv kv
    have kterm : flats.length*(256+522234460*w) ≤ 1566703636*L^2 := by
      rw [Nat.mul_add,Nat.mul_comm flats.length 256,Nat.mul_left_comm flats.length,
        Nat.mul_comm flats.length w]
      have hl : L ≤ L^2 := by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide))
      omega
    have align : 112*w*flats.length ≤ 336*L^2 := by rw [Nat.mul_assoc]; omega
    have p1 : L ≤ L^10 := by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ 10 by decide))
    have p2 := Nat.pow_le_pow_right pos (show 2 ≤ 10 by decide)
    have p4 := Nat.pow_le_pow_right pos (show 4 ≤ 10 by decide)
    have p9 := Nat.pow_le_pow_right pos (show 9 ≤ 10 by decide)
    change ((flats.map (Affine.stagePlan n u)).map (sourceTermCost 0 w)).sum+
      20993+213392801*w+flats.length*(256+522234460*w)+
      (flats.map fun r => 4+12*(Affine.stagePlan n n r).rows.length).sum+112*w*flats.length+
      originalRunSteps flats n w u 0+terminalCoverCost u flats.length (rectangleCap flats) w ≤ _
    omega

end HittingXor.ER
