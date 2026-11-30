import HittingXor.OriginalSaturation
import HittingXor.CertificateExclusions

namespace HittingXor.ER

def positiveHits (xs : List Nat) : Clause := xs.map (·,true)

private theorem alignAppend (p : AlignedWires R as bs) (q : AlignedWires R cs ds) :
    AlignedWires R (as++cs) (bs++ds) := by
  induction p with
  | nil => exact q
  | cons rel _ ih => exact .cons rel ih

theorem AlignedWires.reverse (p : AlignedWires R as bs) :
    AlignedWires R as.reverse bs.reverse := by
  induction p with
  | nil => exact .nil
  | cons rel _ ih =>
    simp only [List.reverse_cons]
    exact alignAppend ih (.cons rel .nil)

theorem AlignedWires.sameLength (p : AlignedWires R as bs) :
    as.length = bs.length := by induction p <;> simp_all

/-- Replace every positive source hit by the corresponding real
    canonical hit, citing the guarded equivalence clauses. -/
theorem transportCoverFrom (tag : Lit) (eq : AlignedWires (GuardedWireEq f [tag]) as bs)
    (used : Clause) (has : positiveHits as ++ tag::used ∈ f) :
    ∃ g, ∃ t : Trace f g, tag::(positiveHits bs.reverse ++ used) ∈ g ∧
      t.cost ≤ 4*as.length := by
  cases eq with
  | nil => exact ⟨f,.nil,has,by simp [Trace.cost]⟩
  | @cons a b as bs hEq rest =>
    let next : Clause := positiveHits as ++ tag::(b,true)::used
    have step : ∃ g, ∃ t : Trace f g, next ∈ g ∧ t.cost ≤ 4 := by
      rcases hEq with rfl|rel
      · exact ⟨_,.weak (b := next) has (by simp [next,positiveHits,or_assoc,or_left_comm,or_comm]) .nil,
          List.mem_cons_self ..,by change 1 ≤ 4; decide⟩
      · exact orientedResolve a _ _ (positiveHits as ++ tag::used) [tag,(b,true)] next
          has (rel true) (by simp [positiveHits]) (by simp [or_assoc,or_left_comm,or_comm])
          (by simp [next,or_assoc,or_left_comm,or_comm])
    obtain ⟨mid,t,now,tc⟩ := step
    obtain ⟨g,u,goal,uc⟩ := transportCoverFrom tag
      (rest.mono (fun _ _ e => e.keep t)) ((b,true)::used) now
    refine ⟨g,t.thenDo u,?_,?_⟩
    · simpa [positiveHits,List.reverse_cons,List.map_append,List.append_assoc] using goal
    · rw [Trace.costThen,List.length_cons,Nat.mul_succ]
      omega

termination_by as.length
decreasing_by simp_wf; subst_vars; simp

theorem transportCover (tag : Lit) (eq : AlignedWires (GuardedWireEq f [tag]) as bs)
    (has : positiveHits as ∈ f) :
    ∃ g, ∃ t : Trace f g, tag::positiveHits bs.reverse ∈ g ∧ t.cost ≤ 1+4*as.length := by
  let target : Clause := positiveHits as ++ [tag]
  let root : Trace f (target::f) := .weak (b := target) has (fun _ h => List.mem_append.mpr (Or.inl h)) .nil
  obtain ⟨g,u,has,uc⟩ := transportCoverFrom tag (eq.mono (fun _ _ e => e.keep root)) [] (List.mem_cons_self ..)
  exact ⟨g,root.thenDo u,by simpa using has,by rw [Trace.costThen]; exact Nat.add_le_add_left uc 1⟩

theorem mergeCoverChoices (id : Nat) (cover : Clause)
    (left : (id,true)::cover ∈ f) (right : (id,false)::cover ∈ f) :
    ∃ g, ∃ t : Trace f g, cover ∈ g ∧ t.cost ≤ 2 := by
  let both : Clause := resolvent true cover cover
  let t : Trace f (cover::both::f) := .res (s := true) left right <|
    .weak (List.mem_cons_self ..) (by simp [both,resolvent]) .nil
  exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩

private theorem WordUnits.firstFull (p : WordUnits f (low::high) (capacityBits w 0)) (fit : 0 < w) :
    [(low,true)] ∈ f := by
  cases w with
  | zero => omega
  | succ w =>
    change WordUnits f (low::high) (true::List.replicate w false) at p
    cases p with
    | cons head _ => exact head


def finalHitMatchCost (depth k cap : Nat) : Nat :=
  k*(5+cap*(112+parityGuardCost [(0,false)]*depth))

theorem emitFinalHitAlignment (cert : Affine.Certificate n original) (ws : List Nat) (input : Nat) (bit : Bool)
    (truth z : Nat) (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    {terms : List (SourceCountTerm arena w)}
    (p : SourceCountTerms f ws truth z (cert.flats.map (Affine.stagePlan n 0)) terms)
    (small : ∀ y ∈ terms, input < y.start) (prior : input < canonLo)
    (hits : Fin cert.flats.length → Nat)
    (canonical : ∀ i, RowMask f canonLo canonHi (input::ws) (Affine.stagePlan n 0 cert.flats[i.val]).rows
      truth z (hits i)) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g [(input,!bit)])
        (terms.map fun k => (k.childHit bit).val) (List.ofFn hits) ∧
      t.cost ≤ finalHitMatchCost ws.length cert.flats.length (rectangleCap cert.flats) := by
  let k := cert.flats.length
  let cap := rectangleCap cert.flats
  let source := cert.flats.map (Affine.stagePlan n 0)
  have termsLen : terms.length = k := by simpa [source,k] using p.lengthEq
  let ix (i : Fin k) : Fin terms.length := ⟨i.val,by rw [termsLen]; exact i.isLt⟩
  let olds (i : Fin k) : Nat := (terms[(ix i).val].childHit bit).val
  have oldShape : (terms.map fun k => (k.childHit bit).val) = List.ofFn olds := by
    apply List.ext_getElem (by simp [termsLen])
    intro i hi hj
    simp [olds,ix,List.getElem_ofFn]
  have oneStep (i : Fin k) : ∃ g, ∃ t : Trace f g, GuardedWireEq g [(input,!bit)] (olds i) (hits i) ∧
      t.cost ≤ 5+cap*(112+parityGuardCost [(0,false)]*ws.length) := by
    have existsAt : i.val < source.length := by simp [source]; exact i.isLt
    have dat := p.validAt i.val existsAt
    have m := dat.2.2.2.2.2.2.2.2 bit
    have plen : source[i.val] = Affine.stagePlan n 0 cert.flats[i.val] := List.getElem_map ..
    rw [plen] at m
    obtain ⟨g,t,eq,tc⟩ := RowMask.restrictCongruence ws input bit _ truth z one z0
      (Or.inl (small _ (List.getElem_mem (ix i).isLt))) (Or.inl prior) m (canonical i)
    have current : (Affine.stagePlan n 0 cert.flats[i.val]).rows.length ≤ cap := by
      simpa [Affine.stagePlan,Affine.project,cap] using rectangleCapBound cert.flats _ (List.getElem_mem i.isLt)
    have hc := Nat.mul_le_mul_right (112+parityGuardCost [(0,false)]*ws.length) current
    exact ⟨g,t,eq,by omega⟩
  obtain ⟨g,t,eq,tc⟩ := emitFamilyAlignment olds hits [(input,!bit)] _ oneStep
  rw [oldShape]
  exact ⟨g,t,eq,tc⟩

def terminalCoverCost (depth k cap w : Nat) : Nat :=
  2*leafReplayCost depth k cap w+4052*w+2*finalHitMatchCost depth k cap+8*k+14

set_option maxRecDepth 8192 in
/-- Close the original-coordinate leaf on the exact canonical hit
    vector used by CNF-linked negative clauses. No fresh cover
    assumptions or semantic equalities stand in for resolutions. -/
theorem emitTerminalCanonicalCover (cert : Affine.Certificate n original) (ws : List Nat)
    (input : Nat) (depth : ws.length+1 = n)
    (truth z : Nat) (hi arena w : Nat) (space : hi ≤ arena) (positive : 0 < w)
    (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f) (small : ∀ j ∈ ws, j < arena)
    (hf : Bounded arena f) (flags : Fin 8 → Fin hi)
    {terms : List (SourceCountTerm m w)} {sums : SplitCount m w}
    (layer : CertificateFlaggedLayer f lo m p hi ws 0 w (cert.flats.map (Affine.stagePlan n 0))
      terms sums truth z parent (fun i => (flags i).val))
    (parentFull : WordUnits f sums.parent.raw (capacityBits w 1))
    (older : input < lo) (prior : input < canonLo) (capHistory : canonHi ≤ arena)
    (hits : Fin cert.flats.length → Fin canonHi)
    (canonical : ∀ i, RowMask f canonLo canonHi (input::ws) (Affine.stagePlan n 0 cert.flats[i.val]).rows
      truth z (hits i).val) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ finish g, ∃ e : Emission f g,
      arena ≤ finish ∧ Bounded finish g ∧ positiveHits (List.ofFn fun i => (hits i).val) ∈ g ∧
      finish ≤ arena+2*pairOnlyArena ws.length k cap ∧
      e.cost ≤ terminalCoverCost ws.length k cap w := by
  dsimp only
  let k := cert.flats.length
  let cap := rectangleCap cert.flats
  let oldL := terms.map fun t => (t.childHit false).val
  let oldR := terms.map fun t => (t.childHit true).val
  let canon := List.ofFn (fun i : Fin k => (hits i).val)
  obtain ⟨a,g,t,up,bg,le,⟨low,high,leftRaw,cover⟩,firstSize,tc⟩ :=
    emitSourceLeafBelowAndCover cert ws depth false truth z hi arena w space positive
      one z0 small hf flags layer
  obtain ⟨b,g',r,grow,bg',ri,⟨low',high',rightRaw,cover'⟩,secondSize,rc⟩ :=
    emitSourceLeafBelowAndCover cert ws depth true truth z hi a w (Nat.le_trans space up) positive
      (t.keep _ one) (t.keep _ z0) (fun j h => Nat.lt_of_lt_of_le (small _ h) up) bg flags (layer.retain t.keep)
  have lShape : sums.left.raw = low::high := by simpa [SplitCount.side,branchTag] using leftRaw
  have rShape : sums.right.raw = low'::high' := by simpa [SplitCount.side,branchTag] using rightRaw
  let em := t.append r
  let old := layer.retain em.keep
  obtain ⟨g₁,u,fullL,fullR,uc⟩ := old.checked.replaySaturation old.witness (em.keep _ one)
    (em.keep _ z0) (WordUnits.keep parentFull em.keep) (r.keep _ le) ri
  rw [lShape] at fullL
  rw [rShape] at fullR
  obtain ⟨_,v,gL,vc⟩ := closeSaturatedLeaf low (positiveHits oldL.reverse)
    (u.keep _ (r.keep _ cover)) (fullL.firstFull positive)
  obtain ⟨_,s,gR,sc⟩ := closeSaturatedLeaf low' (positiveHits oldR.reverse)
    (v.keep _ (u.keep _ cover')) (v.keep _ (fullR.firstFull positive))
  let baseTrace := u.thenDo (v.thenDo s)
  let cur := em.append (.batch baseTrace .nil)
  have forms (x : SourceCountTerm m w) (hx : x ∈ terms) : input < x.start :=
    Nat.lt_of_lt_of_le older (layer.termArenas x hx).1
  have alignLeft := emitFinalHitAlignment cert ws input false truth z (cur.keep _ one) (cur.keep _ z0)
    (layer.sources.keepClauses cur.keep) forms prior (fun i => (hits i).val)
    (fun i => (canonical i).transport cur.keep (Nat.le_refl _) (Nat.le_refl _))
  obtain ⟨mid,x,alignL,xc⟩ := alignLeft
  obtain ⟨gl,xp,lp,xpc⟩ := transportCover (input,true) alignL.reverse
    (x.keep _ (s.keep _ gL))
  let beforeR := x.thenDo xp
  let branch := cur.append (.batch beforeR .nil)
  obtain ⟨mid',y,alignR,yc⟩ := emitFinalHitAlignment cert ws input true truth z (branch.keep _ one)
    (branch.keep _ z0) (layer.sources.keepClauses branch.keep) forms prior (fun i => (hits i).val)
    (fun i => (canonical i).transport branch.keep (Nat.le_refl _) (Nat.le_refl _))
  obtain ⟨gr,yp,rp,ypc⟩ := transportCover (input,false) alignR.reverse
    (y.keep _ (beforeR.keep _ gR))
  let back := y.thenDo yp
  have exactL : (input,true)::positiveHits canon ∈ gr := by
    simpa [canon] using back.keep _ lp
  have exactR : (input,false)::positiveHits canon ∈ gr := by simpa [canon] using rp
  obtain ⟨g₄,j,merged,jc⟩ := mergeCoverChoices input (positiveHits canon) exactL exactR
  let proof := baseTrace.thenDo (beforeR.thenDo (back.thenDo j))
  obtain ⟨out,clipped,bo,clipCost,keep⟩ := proof.keepArena bg'
  have canonicalCover : positiveHits canon ∈ out := keep _ merged (by
    intro lit mem
    obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_ofFn]
    exact Nat.lt_of_lt_of_le (hits ⟨i,by simpa [canon,k] using ‹i < canon.length›⟩).isLt
      (Nat.le_trans capHistory (Nat.le_trans up grow)))
  refine ⟨b,out,em.append (.batch clipped .nil),Nat.le_trans up grow,bo,canonicalCover,by omega,?_⟩
  have count : terms.length = k := by simpa [k] using layer.sources.lengthEq
  simp only [em,Emission.costAppend,Emission.cost,Nat.add_zero,clipCost,proof,
    baseTrace,beforeR,back,Trace.costThen]
  simp only [List.length_reverse,List.length_map,count] at xpc ypc
  change t.cost+r.cost+(u.cost+(v.cost+s.cost)+
    (x.cost+xp.cost+(y.cost+yp.cost+j.cost))) ≤ terminalCoverCost ws.length k cap w
  change x.cost ≤ finalHitMatchCost ws.length k cap at xc
  change y.cost ≤ finalHitMatchCost ws.length k cap at yc
  change t.cost ≤ leafReplayCost ws.length k cap w at tc
  change r.cost ≤ leafReplayCost ws.length k cap w at rc
  unfold terminalCoverCost
  omega

end HittingXor.ER
