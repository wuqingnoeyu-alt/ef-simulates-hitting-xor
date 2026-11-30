import HittingXor.CanonicalCover
import HittingXor.CompactEncoding

namespace HittingXor.ER

private theorem chooseZeroFlat (cert : Affine.Certificate 0 original) :
    ∃ i : Fin cert.flats.length, Affine.holds cert.flats[i.val] [] = true := by
  apply Classical.byContradiction
  intro h
  have empty : ∀ r ∈ cert.flats, Affine.count 0 r = 0 := by
    intro r mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have bad : Affine.holds cert.flats[i] [] = false := by
      cases e : Affine.holds cert.flats[i] []
      · rfl
      · exact False.elim (h ⟨⟨i,hi⟩,e⟩)
    rw [Affine.countCorrect]
    simp [Affine.volume,Affine.cube,Affine.tally,bad,digit]
  have noVolume (xs : List Affine.System) (small : ∀ r ∈ xs, Affine.count 0 r = 0) :
      (xs.map (Affine.count 0)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons r rs ih => simp [small r (List.mem_cons_self ..),
        ih (fun r hr => small r (List.mem_cons_of_mem _ hr))]
  have eq := cert.fullVolume
  rw [noVolume _ empty] at eq
  contradiction

private theorem closeCanonicalCover (hits : Fin k → Nat) (f : Cnf)
    (cover : positiveHits (List.ofFn hits) ∈ f)
    (negative : ∀ i, [(hits i,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [] ∈ g ∧ t.cost ≤ k := by
  obtain ⟨g,t,empty,tc⟩ := stripUnitPrefix (positiveHits (List.ofFn hits)) [] (by simpa using cover)
    (by
      intro l hl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.getElem_ofFn]
      exact negative ⟨i,by simpa using hi⟩)
  exact ⟨g,t,empty,by simpa [positiveHits] using tc⟩

def certificateMainArena (flats : List Affine.System) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | u+1 =>
    let k := flats.length
    let w := stageWordWidth n k
    let src := flats.map (Affine.stagePlan n u)
    (src.map (sourceTermGates 0 w)).sum+71*w+k*(121*w)+
      originalRunGates flats n w u 0+2*pairOnlyArena u k (rectangleCap flats)

def certificateMainCost (flats : List Affine.System) (n : Nat) : Nat :=
  match n with
  | 0 => 5+12*rectangleCap flats
  | u+1 =>
    let k := flats.length
    let w := stageWordWidth n k
    let src := flats.map (Affine.stagePlan n u)
    (src.map (sourceTermCost 0 w)).sum+20993+213392801*w+k*(256+522234460*w)+
      (flats.map fun r => 4+12*(Affine.stagePlan n n r).rows.length).sum+112*w*k+
      originalRunSteps flats n w u 0+
      terminalCoverCost u k (rectangleCap flats) w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
/-- Produce a positive cover on the canonical source hit vector. -/
theorem emitPositiveCanonicalCover (cert : Affine.Certificate n original)
    (br : Bounded base canon) (yes : [(n,true)] ∈ canon) (zero : [(n+1,false)] ∈ canon)
    (hits : Fin cert.flats.length → Fin base)
    (mask : ∀ i : Fin cert.flats.length, RowMask canon (n+2) base (rawCoordinateOrder n true)
      (cert.flats[i.val].map (orientRow n true)) n (n+1) (hits i).val) :
    ∃ arena g, ∃ e : Emission canon g, base ≤ arena ∧ Bounded arena g ∧
      positiveHits (List.ofFn fun i => (hits i).val) ∈ g ∧
      arena ≤ base+certificateMainArena cert.flats n ∧ e.cost ≤ certificateMainCost cert.flats n := by
  let k := cert.flats.length
  let cap := rectangleCap cert.flats
  have baseLo : n+1 < base := br _ zero _ (List.mem_cons_self ..)
  let cover := positiveHits (List.ofFn (fun i : Fin k => (hits i).val))
  cases n with
  | zero =>
    obtain ⟨i,hitTrue⟩ := chooseZeroFlat cert
    have msk : RowMask canon (0+2) base [] (cert.flats[i.val].map (orientRow 0 true))
        0 1 (hits i).val := mask i
    obtain ⟨mid,t,positive,tc⟩ := msk.emptyUnit yes zero
    have logical := orientHolds 0 true cert.flats[i.val] (fun _ => false)
    change Affine.holds (cert.flats[i.val].map (orientRow 0 true)) [] = Affine.holds cert.flats[i.val] [] at logical
    rw [logical,hitTrue] at positive
    have belongs : ((hits i).val,true) ∈ cover := by
      apply List.mem_map.mpr
      refine ⟨(hits i).val,?_,rfl⟩
      exact List.mem_iff_getElem.mpr ⟨i.val,by simpa [k] using i.isLt,by simp [List.getElem_ofFn]⟩
    let v : Trace mid (cover::mid) := .weak positive (by intro j hj; rwa [List.mem_singleton.mp hj]) .nil
    let before := t.thenDo v
    obtain ⟨g,finish,bg,tcost,ret⟩ := before.keepArena br
    have retained : cover ∈ g := ret _ (List.mem_cons_self ..) (by
      intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_ofFn]
      exact (hits _).isLt)
    refine ⟨base,g,.batch finish .nil,Nat.le_refl _,bg,retained,by simp [certificateMainArena],?_⟩
    simp only [Emission.cost,Nat.add_zero,tcost,before,Trace.costThen,certificateMainCost]
    have fixed : v.cost = 1 := rfl
    rw [fixed]
    simp only [List.length_map] at tc
    have size := rectangleCapBound cert.flats _ (List.getElem_mem i.isLt)
    change (cert.flats[i.val]).length ≤ cap at size
    change t.cost+1 ≤ 5+12*cap
    omega
  | succ u =>
    let n := u+1
    let w := stageWordWidth n k
    let src := cert.flats.map (Affine.stagePlan n u)
    have nSmall : n < base := Nat.lt_trans (Nat.lt_succ_self n) baseLo
    have uSmall : u < base := Nat.lt_trans (Nat.lt_succ_self u) nSmall
    let truth : Fin base := ⟨n,nSmall⟩
    let falsePin : Fin base := ⟨n+1,baseLo⟩
    obtain ⟨m,p,hi,ts,sums,parent,flags,g,initial,bg,layer,sz,ic⟩ :=
      emitFlaggedCertificateBoundary cert [] u (by simp) truth falsePin yes zero (by simp) br
    have fold : CountRippleFold g base m falsePin.val (ts.map fun t => t.count.parent.raw)
        (List.replicate w falsePin.val) sums.parent.raw := by
      simpa [SplitCount.side] using layer.folds 0
    obtain ⟨root,r,rootPins,rc⟩ := replayCertificateRoot cert layer.sources fold (initial.keep _ yes)
      (initial.keep _ zero)
    obtain ⟨rootCtx,clean,rootRange,cc,gateKeep⟩ := r.keepArena bg
    have grew : m ≤ hi := Nat.le_trans layer.lowerParent layer.upperCap
    have oldHi : base ≤ hi := Nat.le_trans layer.lowerCount grew
    have units := rootPins.keepArena (fun j hj => Nat.lt_of_lt_of_le (sums.parent.rawBound _ hj) grew) gateKeep
    let front := initial.append (.batch clean .nil)
    let rest := List.range u
    have depth : ([] : List Nat).length+(rest.length+1) = n := by simp [rest,n]
    have ready : CertificateFlaggedLayer rootCtx base m p hi [] rest.length w
        (cert.flats.map (Affine.stagePlan n rest.length)) ts sums truth.val falsePin.val
        parent.val (fun i => (flags i).val) := by
      simpa [rest] using layer.retain clean.keep
    have allFull : WordUnits rootCtx sums.parent.raw (capacityBits w (rest.length+1)) := by
      simpa [rest] using units
    obtain ⟨lo,m',p',h,tail,terminalSums,bottom,bottomFlags,ctx,main,up,early,bc,terminal,saturated,gc,mc⟩ :=
      emitOriginalSaturationRun cert [] rest depth base (Nat.le_refl _) (wordUp oldHi truth) (wordUp oldHi falsePin)
        truth.isLt falsePin.isLt (front.keep _ yes) (front.keep _ zero) (by simp)
        (fun j hj => Nat.lt_trans (List.mem_range.mp hj) uSmall) rootRange parent flags
        ready allFull
    simp only [rest,List.length_range,List.length_nil] at gc mc
    let begin := front.append main
    let ws := rest.reverse ++ ([] : List Nat)
    have len : ws.length+1 = n := by simp [ws,rest,n]
    have wsLen : ws.length = u := by simp [ws,rest]
    have pane : u < lo := Nat.lt_of_lt_of_le uSmall early
    have beforeCanonical : u < n+2 := Nat.lt_trans (Nat.lt_succ_self u)
      (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n+1)))
    have older : u < h := Nat.lt_of_lt_of_le uSmall (Nat.le_trans oldHi up)
    have exactOrder : u::ws = rawCoordinateOrder n true := by
      simp [ws,rest,n,rawCoordinateOrder,List.range_succ,List.reverse_append]
    have small : ∀ j ∈ ws, j < h := by
      intro j hj
      have jl : j < u := by simpa [ws,rest] using hj
      exact Nat.lt_trans jl older
    obtain ⟨arena,c,closing,retainedHi,bf,positive,fs,fc⟩ :=
      emitTerminalCanonicalCover cert ws u len n (n+1) h h w (Nat.le_refl _) (by simp [w,stageWordWidth])
        (begin.keep _ yes) (begin.keep _ zero) small bc bottomFlags terminal saturated pane beforeCanonical
        (Nat.le_trans oldHi up) hits (by
          intro j
          have msk := (mask j).transport begin.keep (Nat.le_refl _) (Nat.le_refl _)
          simpa only [exactOrder,show orientRow n true = Affine.reverseRow n from rfl,Affine.stagePlan,Affine.project] using msk)
    rw [wsLen] at fs fc
    let proof := begin.append closing
    have grewCanon : base ≤ arena := Nat.le_trans oldHi (Nat.le_trans up retainedHi)
    refine ⟨arena,c,proof,grewCanon,bf,positive,?_,?_⟩
    · simp only [List.length_nil] at sz
      have rootBound : hi ≤ base+(src.map (sourceTermGates 0 w)).sum+71*w+k*(121*w) := by
        simpa only [src,List.length_map] using sz
      change h ≤ hi+originalRunGates cert.flats n w u 0 at gc
      change arena ≤ h+2*pairOnlyArena u k cap at fs
      change arena ≤ base+((src.map (sourceTermGates 0 w)).sum+71*w+k*(121*w)+
        originalRunGates cert.flats n w u 0+2*pairOnlyArena u k cap)
      omega
    · simp only [proof,begin,front,Emission.costAppend,Emission.cost,Nat.add_zero,cc]
      simp only [List.length_nil] at ic
      have start : initial.cost ≤ (src.map (sourceTermCost 0 w)).sum+20993+213392801*w+k*(256+522234460*w) := by
        simpa only [src,List.length_map] using ic
      change r.cost ≤ (cert.flats.map fun rr => 4+12*(Affine.stagePlan n n rr).rows.length).sum+112*w*k at rc
      change main.cost ≤ originalRunSteps cert.flats n w u 0 at mc
      change closing.cost ≤ terminalCoverCost u k cap w at fc
      change initial.cost+r.cost+main.cost+closing.cost ≤
        (src.map (sourceTermCost 0 w)).sum+20993+213392801*w+k*(256+522234460*w)+
        (cert.flats.map fun rr => 4+12*(Affine.stagePlan n n rr).rows.length).sum+112*w*k+
        originalRunSteps cert.flats n w u 0+terminalCoverCost u k cap w
      omega

/-- Construct an Extended Resolution refutation from a standard affine
    hitting certificate. The positive cover and original-CNF negative units
    use exactly the same canonical hit IDs. -/
theorem emitAffineRefutation (cert : Affine.Certificate n original) (bounded : Bounded n original)
    (M : Nat) (widthBound : ∀ c ∈ original, c.length ≤ M) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ b q, b ≤ k*M ∧ q ≤ k*k+b ∧
      ∃ arena, ∃ hits : Fin k → Fin arena, ∃ g, ∃ e : Emission original g,
        Bounded arena g ∧ [] ∈ g ∧ positiveHits (List.ofFn (fun i => (hits i).val)) ∈ g ∧
        (∀ i, [((hits i).val,false)] ∈ g) ∧
        arena ≤ n+exclusionArena n k cap b q+certificateMainArena cert.flats n ∧
        e.cost ≤ exclusionBudget n k cap b q M+certificateMainCost cert.flats n+k := by
  dsimp only
  obtain ⟨b,q,bc,qc,base,_,hits,bound,_,m,e,bg,y,z,mask,_,negative,tc⟩ :=
    emitCertificateExclusionsOriented true cert bounded M widthBound
  obtain ⟨arena,ctx,c,le,bc',positive,arenaBound,cc⟩ :=
    emitPositiveCanonicalCover cert bg y z hits mask
  obtain ⟨out,t,empty,sc⟩ := closeCanonicalCover (fun i => (hits i).val) ctx positive
    (fun i => c.keep _ (negative i))
  obtain ⟨g,u,finished,uc,keep⟩ := t.keepArena bc'
  let proof := e.append (c.append (.batch u .nil))
  let hitVec : Fin cert.flats.length → Fin arena := fun i => wordUp le (hits i)
  refine ⟨b,q,bc,qc,arena,hitVec,g,proof,finished,keep _ empty (by simp),u.keep _ positive,
    fun i => u.keep _ (c.keep _ (negative i)),by omega,?_⟩
  simp only [proof,Emission.costAppend,Emission.cost,Nat.add_zero,uc]
  omega


theorem recordLimitMono {u v a b : Nat} (vars : u ≤ v) (refs : a ≤ b) :
    recordLimit u a ≤ recordLimit v b := by
  unfold recordLimit
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 refs) 5)
    (Nat.mul_le_mul (by omega) (by omega))

/-- Encode the complete derivation, not a supplied ER witness.
    This is the explicit charge in the existing dimension-based
    construction budgets; an input-length corollary is separate. -/
theorem emitAffineCompactBits (cert : Affine.Certificate n original) (bounded : Bounded n original)
    (M : Nat) (widthBound : ∀ c ∈ original, c.length ≤ M) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ b q, b ≤ k*M ∧ q ≤ k*k+b ∧
      let space := n+exclusionArena n k cap b q+certificateMainArena cert.flats n
      let steps := exclusionBudget n k cap b q M+certificateMainCost cert.flats n+k
      ∃ arena out, ∃ p : CompactEmission arena (original.map (compact arena)) out,
        [] ∈ out ∧ arena ≤ space ∧
        p.bits.length ≤ (3*steps)*recordLimit space (original.length+3*steps) := by
  dsimp only
  obtain ⟨b,q,bq,qb,arena,_,g,e,range,empty,_,_,ag,sc⟩ :=
    emitAffineRefutation cert bounded M widthBound
  obtain ⟨out,encoded,h,cost⟩ := e.compactBits empty arena range
  refine ⟨b,q,bq,qb,arena,out,encoded,h,ag,Nat.le_trans cost ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 sc)
    (recordLimitMono ag (Nat.add_le_add_left (Nat.mul_le_mul_left 3 sc) _))

end HittingXor.ER
