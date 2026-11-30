import HittingXor.CapDouble
import HittingXor.CapBoundary
import HittingXor.LeafCap
import HittingXor.AdaptiveChain

namespace HittingXor.ER

/-- Compare two already-emitted masks whose row order and coordinates
    are identical. The two masks may use separate Boolean seed pins. -/
theorem RowMask.sameRows (a : RowMask f lA hA ws rs tA zA x)
    (b : RowMask f lB hB ws rs tB zB y)
    (trueA : [(tA,true)] ∈ f) (trueB : [(tB,true)] ∈ f)
    (zeroA : [(zA,false)] ∈ f) (zeroB : [(zB,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g [] x y ∧
      t.cost ≤ 9+rs.length*(parityGuardCost [] * ws.length+46) := by
  obtain ⟨m,first,truePins,fc⟩ := GuardedLitEq.fromUnits (tA,true) (tB,true) true trueA trueB
  obtain ⟨m',second,falsePins,sc⟩ := GuardedLitEq.fromUnits (zA,true) (zB,true) false
    (first.keep _ zeroA) (first.keep _ zeroB)
  let lead := first.thenDo second
  obtain ⟨l,_,ls,ld,lp⟩ := (a.transport lead.keep (Nat.le_refl _) (Nat.le_refl _)).lines
  obtain ⟨r,_,rs',rd,rp⟩ := (b.transport lead.keep (Nat.le_refl _) (Nat.le_refl _)).lines
  have st (i : Fin rs.length) : GuardedWireEq m' []
      (rowSeed tA zA rs[i.val]) (rowSeed tB zB rs[i.val]) := by
    cases e : rs[i.val].rhs
    · simpa [rowSeed,e] using falsePins.toWire
    · simpa [rowSeed,e] using (truePins.keep second).toWire
  have derive (i : Fin rs.length) : ∃ g, ∃ t : Trace m' g,
      GuardedWireEq g [] (l i) (r i) ∧ t.cost ≤ parityGuardCost [] * ws.length := by
    obtain ⟨g,t,eq,tc⟩ := (ls i).guardedCongruence (rs' i) [] (fun _ => false) (by simp)
      (by simp) (by simp) (st i)
    exact ⟨g,t,eq,by simpa [rowCoordinates] using tc⟩
  obtain ⟨mid,tr,aligned,tc⟩ := emitFamilyAlignment l r [] _ derive
  have proj {n : Nat} (ids : Fin n → Nat) (target : Nat) (p : ∀ i, [(target,false),(ids i,false)] ∈ m') :
      ∀ i ∈ List.ofFn ids, [(target,false),(i,false)] ∈ mid := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_ofFn]
    exact tr.keep _ (p ⟨j,by simpa using hj⟩)
  obtain ⟨g,u,eq,uc⟩ := guardedHitCongruenceTwoPins [] tA tB x y
    (tr.keep _ (lead.keep _ trueA)) (tr.keep _ (lead.keep _ trueB))
    (ld.mono tr.keep) (rd.mono tr.keep) (proj l x lp) (proj r y rp) aligned
  refine ⟨g,lead.thenDo (tr.thenDo u),eq,?_⟩
  simp only [lead,Trace.costThen]
  simp only [List.length_ofFn,List.length_nil,Nat.mul_zero,Nat.zero_add] at uc
  rw [Nat.mul_add]
  omega

/-- Pull a concrete exclusion back to the two original hit wires by two
    small resolutions, without identifying semantic equivalents by fiat. -/
theorem pullBackHitPair (x y a b : Nat) (hx : GuardedWireEq f [] x a) (hy : GuardedWireEq f [] y b)
    (exclusion : [(a,false),(b,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(x,false),(y,false)] ∈ g ∧ t.cost ≤ 8 := by
  have first : ∃ g, ∃ t : Trace f g, [(x,false),(b,false)] ∈ g ∧ t.cost ≤ 4 := by
    rcases hx with rfl|h
    · exact ⟨f,.nil,exclusion,by simp [Trace.cost]⟩
    · exact orientedResolve a _ _ [(x,false)] [(b,false)] [(x,false),(b,false)]
        (h true) exclusion (by simp [or_comm]) (by simp) (by simp)
  obtain ⟨g,s,mid,sc⟩ := first
  rcases hy with rfl|h
  · exact ⟨g,s,mid,by omega⟩
  · obtain ⟨k,t,done,tc⟩ := orientedResolve b _ _ [(y,false)] [(x,false)] [(x,false),(y,false)]
      (s.keep _ (h true)) mid (by simp [or_comm]) (by simp [or_comm]) (by simp [or_comm])
    exact ⟨k,s.thenDo t,done,by rw [Trace.costThen]; omega⟩


def slicedRows (n : Nat) (bit : Bool) (rs : Affine.System) : Affine.System :=
  (Affine.stagePlan n 0 rs).rows.map (fun e => Affine.restrict e bit)

theorem slicedRowsLength (n : Nat) (bit : Bool) (rs : Affine.System) :
    (slicedRows n bit rs).length = rs.length := by
  simp [slicedRows,Affine.stagePlan,Affine.project]

theorem sliceHolds (n len : Nat) (fits : len+1 = n) (bit : Bool) (rs : Affine.System)
    (x : List Bool) (size : x.length = len) :
    Affine.holds (slicedRows n bit rs) x = Affine.holds rs (bit::x).reverse := by
  have e : (bit::x).reverse.length = n := by simp [size,fits]
  have h := Affine.reverseSystemHolds rs (bit::x).reverse
  rw [e,List.reverse_reverse] at h
  rw [← h]
  simp only [slicedRows,Affine.stagePlan,Affine.project,Affine.holds,List.all_map,Function.comp_def]
  congr 1
  funext row
  exact Affine.restrictCorrect (Affine.reverseRow n row) bit x

theorem slicesApart (cert : Affine.Certificate n original) (len : Nat) (fits : len+1 = n) (bit : Bool) :
    (cert.flats.map (slicedRows n bit)).Pairwise (Affine.Apart len) := by
  rw [List.pairwise_map]
  exact cert.disjoint.imp (fun apart x size yes => by
    rw [sliceHolds n len fits bit _ x size] at yes ⊢
    apply apart (bit::x).reverse (by simp [size,fits]) yes)

theorem SourceCountTerms.validAt
    {ts : List (SourceCountTerm a w)}
    (p : SourceCountTerms f ws truth z src ts) (i : Nat) (hi : i < src.length) :
    ts[i]'(by rw [p.lengthEq]; exact hi) |>.Valid f ws src[i] truth z := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h rest ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using hi)

private theorem alignedLookup (p : AlignedWires R as bs) (i : Nat)
    (l : i < as.length) (r : i < bs.length) : R as[i] bs[i] := by
  induction p generalizing i with
  | nil => simp at l
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using l) (by simpa using r)

theorem emitPulledBackExclusions (a b : Fin k → Nat)
    (matched : AlignedWires (GuardedWireEq f []) (List.ofFn a) (List.ofFn b))
    (prior : ∀ i j, i.val < j.val → [(b i,false),(b j,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      (List.ofFn a).Pairwise (fun a b => [(a,false),(b,false)] ∈ g) ∧
      t.cost ≤ 8*k*k := by
  let ps := flatPairs k
  let clause (p : Fin k × Fin k) : Clause := [(a p.1,false),(a p.2,false)]
  let cs := ps.map clause
  have aligned (i : Fin k) : GuardedWireEq f [] (a i) (b i) := by
    have h := alignedLookup matched i.val (by simpa using i.isLt) (by simpa using i.isLt)
    simpa only [List.getElem_ofFn] using h
  obtain ⟨g,t,h,cost⟩ := deriveBatch f cs 8 (by
    intro c cm
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp cm
    exact pullBackHitPair _ _ _ _ (aligned i) (aligned j) (prior i j ((memFlatPairs i j).mp hp)))
  refine ⟨g,t,?_,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j li lj lt
    rw [List.getElem_ofFn,List.getElem_ofFn]
    apply h
    exact List.mem_map.mpr ⟨(⟨i,by simp_all⟩,⟨j,by simp_all⟩),(memFlatPairs _ _).mpr lt,rfl⟩
  · simp only [cs,List.length_map] at cost
    have k0 := Nat.mul_le_mul_right 8 (flatPairsLength k)
    exact Nat.le_trans cost (by simpa [ps,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using k0)


private theorem slicedRectangle (n : Nat) (bit : Bool) (flats : List Affine.System) :
    rectangleCap (flats.map (slicedRows n bit)) = rectangleCap flats := by
  induction flats with
  | nil => rfl
  | cons x xs ih =>
    change max (slicedRows n bit x).length (rectangleCap (xs.map (slicedRows n bit))) = max x.length (rectangleCap xs)
    rw [slicedRowsLength,ih]

def pairOnlyArena (depth count cap : Nat) : Nat :=
  let r := count*cap
  let q := (flatPairs count).length
  2+depth*(5*(r+q*(r+1)))+count*cap

def pairOnlyCost (depth count cap : Nat) : Nat :=
  let r := count*cap
  let q := (flatPairs count).length
  let lanes := r+q*(r+1)
  let rules := q*(r+2)
  4+(depth*(5*lanes)+count*cap)+
    (8*rules+depth*(rules*(128*(35*lanes+21)))+count*(cap*(cap+1))+q*(25*r+2))

set_option maxRecDepth 8192 in
/-- At the last boundary, restrict the original affine systems by the
    actual final bit. Construct the pairwise exclusion proof syntactically
    and replay it onto the exact child hit IDs used by the existing counts. -/
theorem emitLeafSourceExclusions (cert : Affine.Certificate n original) (ws : List Nat) (depth : ws.length+1 = n)
    (bit : Bool) (truth z : Nat) (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    {terms : List (SourceCountTerm a w)}
    (data : SourceCountTerms f ws truth z (cert.flats.map (Affine.stagePlan n 0)) terms)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (oldIds : ∀ t ∈ terms, (t.childHit bit).val < base) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ m g, ∃ e : Emission f g, base ≤ m ∧ Bounded m g ∧
      (terms.map fun t => (t.childHit bit).val).Pairwise (fun a b => [(a,false),(b,false)] ∈ g) ∧
      m ≤ base+pairOnlyArena ws.length k cap ∧
      e.cost ≤ pairOnlyCost ws.length k cap+
        k*(9+cap*(parityGuardCost [] * ws.length+46))+8*k*k := by
  dsimp only
  let k := cert.flats.length
  let cap := rectangleCap cert.flats
  let slices := cert.flats.map (slicedRows n bit)
  let src := cert.flats.map (Affine.stagePlan n 0)
  have count : terms.length = k := by simpa [src,k] using data.lengthEq
  obtain ⟨m,_,canonical,sz,_,g,run,bg,ct,cz,masks,pairs,price⟩ :=
    emitAllFlatExclusions ws slices (slicesApart cert ws.length depth bit) small hf
  let ix (j : Fin k) : Fin slices.length := ⟨j.val,by simp [slices]; exact j.isLt⟩
  let idx (j : Fin k) : Fin terms.length := ⟨j.val,by omega⟩
  let old (j : Fin k) := (terms[(idx j).val].childHit bit).val
  let newer (j : Fin k) := (canonical (ix j)).val
  have eTerms : terms.map (fun t => (t.childHit bit).val) = List.ofFn old := by
    apply List.ext_getElem (by simp [count])
    intro j hj h'
    simp [old,idx,List.getElem_ofFn]
  have steps (i : Fin k) : ∃ g', ∃ p : Trace g g', GuardedWireEq g' [] (old i) (newer i) ∧
      p.cost ≤ 9+cap*(parityGuardCost [] * ws.length+46) := by
    have fi : i.val < src.length := by simp [src]; exact i.isLt
    have raw := data.validAt i.val fi
    have part := raw.2.2.2.2.2.2.2.2 bit
    have termEq : (src[i.val]).rows.map (fun e => Affine.restrict e bit) = slices[(ix i).val] := by
      simp [src,slices,ix,slicedRows]
    rw [termEq] at part
    have aux := part.transport run.keep (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨mid,t,eq,tc⟩ := aux.sameRows (masks (ix i)) (run.keep _ one) ct (run.keep _ z0) cz
    have len : slices[(ix i).val].length ≤ cap := by
      simp only [slices,ix,List.getElem_map,slicedRowsLength,cap]
      exact rectangleCapBound _ _ (List.getElem_mem i.isLt)
    have b := Nat.mul_le_mul_right (parityGuardCost [] * ws.length+46) len
    exact ⟨mid,t,eq,by omega⟩
  obtain ⟨mid,a',aligned,ac⟩ := emitFamilyAlignment old newer [] _ steps
  obtain ⟨out,b',exclusions,bc⟩ := emitPulledBackExclusions old newer aligned
    (fun i j ij => a'.keep _ (pairs (ix i) (ix j) ij))
  obtain ⟨done,proof,bound,pc,keep⟩ := (a'.thenDo b').keepArena bg
  have grows : base ≤ m := by
    have d := bg _ cz _ (List.mem_cons_self ..)
    omega
  rw [← eTerms] at exclusions
  have applied : (terms.map fun t => (t.childHit bit).val).Pairwise (fun a b => [(a,false),(b,false)] ∈ done) := by
    rw [List.pairwise_iff_getElem] at exclusions ⊢
    intro i j li lj ij
    apply keep _ (exclusions i j li lj ij)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · apply Nat.lt_of_lt_of_le _ grows
      simpa only [Prod.fst,List.getElem_map] using oldIds _ (List.getElem_mem (by simpa using li))
    · apply Nat.lt_of_lt_of_le _ grows
      simpa only [Prod.fst,List.getElem_map] using oldIds _ (List.getElem_mem (by simpa using lj))
  have sliceCount : slices.length = k := by simp [slices,k]
  have sliceCap : rectangleCap slices = cap := slicedRectangle _ _ _
  refine ⟨m,done,run.append (.batch proof .nil),grows,bound,applied,?_,?_⟩
  · rw [sliceCount,sliceCap] at sz
    simpa [pairOnlyArena,Nat.add_assoc] using sz
  · rw [Emission.costAppend]
    simp only [Emission.cost,Nat.add_zero,pc,Trace.costThen]
    rw [sliceCount,sliceCap] at price
    have pcost : run.cost ≤ pairOnlyCost ws.length k cap := price
    change run.cost+(a'.cost+b'.cost) ≤ pairOnlyCost ws.length k cap+
      k*(9+cap*(parityGuardCost [] * ws.length+46))+8*k*k
    omega


private theorem physicalLeafTerm (w : Nat) (c h : Fin arena) (z : [(c.val,false)] ∈ f) :
    LeafTerm f (hitWord (w+1) 0 c h).raw h.val := by
  have eq : (hitWord (w+1) 0 c h).raw = h.val :: List.replicate w c.val := by
    simp [WidthWord.raw,hitWord,weightedWord,List.take_replicate,Nat.min_eq_left (Nat.le_succ _)]
  refine ⟨_,eq,?_⟩
  intro i hi
  rw [(List.mem_replicate.mp hi).2]
  exact z

private theorem sourceLeafTermData {terms : List (SourceCountTerm base w)}
    (s : SourceCountTerms f ws truth zero src terms)
    (free : ∀ k ∈ src, (k : Affine.Summary).free = 0)
    (bit : Bool) (z : [(zero,false)] ∈ f) (positive : 0 < w) :
    AlignedWires (LeafTerm f) (terms.map fun t => (t.count.side (branchTag bit)).raw)
      (terms.map fun t => (t.childHit bit).val) := by
  revert positive
  induction s with
  | nil => intro _; exact .nil
  | @cons ss _ width ts summary t valid _ ih =>
    intro positive
    have pin := valid.2.1
    have e := free summary (List.mem_cons_self ..)
    have wgte : (t.count.side (branchTag bit)).raw =
        (hitWord width 0 t.zero (t.childHit bit)).raw := by
      cases bit
      · simpa [SplitCount.side,branchTag,e] using valid.2.2.2.2.1
      · simpa [SplitCount.side,branchTag,e] using valid.2.2.2.2.2.1
    refine .cons ?_ (ih (fun k h => free k (List.mem_cons_of_mem _ h)) positive)
    change LeafTerm f (t.count.side (branchTag bit)).raw (t.childHit bit).val
    rw [wgte]
    cases width with
    | zero => omega
    | succ w => exact physicalLeafTerm w t.zero (t.childHit bit) (pin.symm ▸ z)

private theorem capPinsLeaf (w truth lowPin : Nat) :
    capPins (w+1) 0 truth lowPin = truth::List.replicate w lowPin := by
  simp [capPins,capacityBits]

def leafReplayCost (depth count cap width : Nat) : Nat :=
  pairOnlyCost depth count cap+count*(9+cap*(parityGuardCost [] * depth+46))+
    14*count*count+(504+112*(width-1))*count+150+80*(width-1)

set_option maxRecDepth 8192 in
/-- No overflow on one actual child of the final source boundary.
    The child words, comparator, and hit IDs are the same ones used
    in the preceding adaptive chain. -/
theorem emitSourceLeafBelowAndCover (cert : Affine.Certificate n original) (ws : List Nat) (depth : ws.length+1 = n)
    (bit : Bool) (truth zeroId : Nat) (hi arena w : Nat) (arenaFits : hi ≤ arena) (wpos : 0 < w)
    (one : [(truth,true)] ∈ f) (z0 : [(zeroId,false)] ∈ f)
    (small : ∀ j ∈ ws, j < arena) (hf : Bounded arena f)
    (flags : Fin 8 → Fin hi)
    {terms : List (SourceCountTerm m w)} {sums : SplitCount m w}
    (layer : CertificateFlaggedLayer f lo m p hi ws 0 w (cert.flats.map (Affine.stagePlan n 0))
      terms sums truth zeroId parent (fun i => (flags i).val)) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ fin g, ∃ em : Emission f g, arena ≤ fin ∧ Bounded fin g ∧
      [((flags (if bit then 3 else 2)).val,true)] ∈ g ∧
      (∃ low high, (sums.side (branchTag bit)).raw = low::high ∧
        (low,false)::((terms.map fun t => (t.childHit bit).val).reverse.map (·,true)) ∈ g) ∧
      fin ≤ arena+pairOnlyArena ws.length k cap ∧ em.cost ≤ leafReplayCost ws.length k cap w := by
  dsimp only
  let k := cert.flats.length
  let cap := rectangleCap cert.flats
  have oldIds : ∀ t ∈ terms, (t.childHit bit).val < arena := by
    intro t ht
    exact Nat.lt_of_lt_of_le (t.childHit bit).isLt
      (Nat.le_trans (layer.termArenas t ht).2 (Nat.le_trans layer.lowerParent (Nat.le_trans layer.upperCap arenaFits)))
  obtain ⟨fin,g,extend,under,bg,pairs,space,ec⟩ :=
    emitLeafSourceExclusions cert ws depth bit truth zeroId one z0 layer.sources small hf oldIds
  have counted := layer.retain extend.keep
  cases w with
  | zero => omega
  | succ w =>
    let termWords := terms.map fun t => (t.count.side (branchTag bit)).raw
    let target := sums.side (branchTag bit)
    have dfree (s : Affine.Summary) (mem : s ∈ cert.flats.map (Affine.stagePlan n 0)) : s.free = 0 := by
      obtain ⟨rs,_,rfl⟩ := List.mem_map.mp mem
      simp [Affine.stagePlan,Affine.project]
    have dl := sourceLeafTermData counted.sources dfree bit (extend.keep _ z0) (Nat.zero_lt_succ _)
    have widths : ∀ a ∈ termWords, a.length ≤ w+1 := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      simp [WidthWord.raw,(x.count.side (branchTag bit)).length]
    obtain ⟨m₁,tr,low,high,eq,cover,clear,tc⟩ :=
      replayLeafFold (counted.folds (branchTag bit)) dl widths (extend.keep _ z0) pairs
    have highLen : high.length = w := by
      have len : target.raw.length = w+1 := by simp [WidthWord.raw,target.length]
      change target.raw = low::high at eq
      rw [eq,List.length_cons] at len
      omega
    let kFlag : Fin 8 := if bit then 3 else 2
    have run : CapRipple m₁ p hi truth ((target.raw.map fun j => (j,true)).zip
      ((capPins (w+1) 0 truth zeroId).map fun j => (j,true))) (flags kFlag).val := by
      have h := counted.checked
      cases bit
      · simpa [target,kFlag,SplitCount.side,branchTag] using
          h.leftRun.retain tr.keep (Nat.le_refl _) (Nat.le_refl _)
      · simpa [target,kFlag,SplitCount.side,branchTag] using
          h.rightRun.retain tr.keep (Nat.le_refl _) (Nat.le_refl _)
    rw [eq,capPinsLeaf] at run
    simp only [List.map_cons,List.zip_cons_cons] at run
    have r := tr.keep _ (extend.keep _ one)
    obtain ⟨m₂,s,unit,sc⟩ := run.replayLeafBelow (by simpa [Lit.phase] using r) (by
      intro q hm
      obtain ⟨a,b⟩ := List.of_mem_zip hm
      obtain ⟨u,hu,eu⟩ := List.mem_map.mp a
      obtain ⟨v,hv,ev⟩ := List.mem_map.mp b
      rw [← eu,← ev]
      have rv := (List.mem_replicate.mp hv).2
      cases rv
      exact ⟨by simpa [Lit.phase] using clear u hu,by simpa [Lit.phase] using tr.keep _ (extend.keep _ z0)⟩) r
    obtain ⟨out,safe,bh,cost,inc⟩ := (tr.thenDo s).keepArena bg
    have ok := inc _ unit (by
      intro j hm
      rw [List.mem_singleton.mp hm]
      exact Nat.lt_of_lt_of_le (flags kFlag).isLt (Nat.le_trans arenaFits under))
    have coverStill : (low,false)::((terms.map fun t => (t.childHit bit).val).reverse.map (·,true)) ∈ out := by
      apply inc _ (s.keep _ cover)
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hh
      · have h : low ∈ target.raw := by rw [eq]; simp
        exact Nat.lt_of_lt_of_le (target.rawBound _ h)
          (Nat.le_trans layer.lowerParent (Nat.le_trans layer.upperCap (Nat.le_trans arenaFits under)))
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hj)
        exact Nat.lt_of_lt_of_le (oldIds t ht) under
    refine ⟨fin,out,extend.append (.batch safe .nil),under,bh,ok,⟨low,high,eq,coverStill⟩,space,?_⟩
    rw [Emission.costAppend]
    simp only [Emission.cost,Nat.add_zero,cost,Trace.costThen]
    have termLen : terms.length = k := by simpa [k] using layer.sources.lengthEq
    simp only [List.length_map,List.length_zip] at tc sc
    rw [termLen] at tc
    rw [highLen,List.length_replicate,Nat.min_self] at sc
    change extend.cost+(tr.cost+s.cost) ≤ leafReplayCost ws.length k cap (w+1)
    unfold leafReplayCost
    rw [Nat.add_sub_cancel]
    change extend.cost ≤ pairOnlyCost ws.length k cap+
      k*(9+cap*(parityGuardCost [] * ws.length+46))+8*k*k at ec
    have allQuad : 8*k*k+6*k*k = 14*k*k := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega


theorem emitSourceLeafBelow (cert : Affine.Certificate n original) (ws : List Nat) (depth : ws.length+1 = n)
    (bit : Bool) (truth zeroId : Nat) (hi arena w : Nat) (arenaFits : hi ≤ arena) (wpos : 0 < w)
    (one : [(truth,true)] ∈ f) (z0 : [(zeroId,false)] ∈ f)
    (small : ∀ j ∈ ws, j < arena) (hf : Bounded arena f)
    (flags : Fin 8 → Fin hi)
    {terms : List (SourceCountTerm m w)} {sums : SplitCount m w}
    (layer : CertificateFlaggedLayer f lo m p hi ws 0 w (cert.flats.map (Affine.stagePlan n 0))
      terms sums truth zeroId parent (fun i => (flags i).val)) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ fin g, ∃ em : Emission f g, arena ≤ fin ∧ Bounded fin g ∧
      [((flags (if bit then 3 else 2)).val,true)] ∈ g ∧
      fin ≤ arena+pairOnlyArena ws.length k cap ∧ em.cost ≤ leafReplayCost ws.length k cap w := by
  dsimp only
  obtain ⟨fin,g,e,up,bg,flag,_,sz,tc⟩ :=
    emitSourceLeafBelowAndCover cert ws depth bit truth zeroId hi arena w arenaFits wpos one z0 small hf flags layer
  exact ⟨fin,g,e,up,bg,flag,sz,tc⟩

set_option maxRecDepth 8192 in
/-- Both terminal children are bounded by one. The actual capped
    comparison proves the parent flag with the same original clauses. -/
theorem emitTerminalBelow (cert : Affine.Certificate n original) (ws : List Nat) (depth : ws.length+1 = n)
    (truth zeroId : Nat) (hi arena w : Nat) (space : hi ≤ arena) (positive : 0 < w)
    (one : [(truth,true)] ∈ f) (z : [(zeroId,false)] ∈ f) (small : ∀ j ∈ ws, j < arena)
    (hf : Bounded arena f) (parent : Fin p) (flags : Fin 8 → Fin hi)
    {terms : List (SourceCountTerm m w)} {sums : SplitCount m w}
    (layer : CertificateFlaggedLayer f lo m p hi ws 0 w (cert.flats.map (Affine.stagePlan n 0))
      terms sums truth zeroId parent.val (fun i => (flags i).val)) :
    let k := cert.flats.length
    let cap := rectangleCap cert.flats
    ∃ finish g, ∃ e : Emission f g, arena ≤ finish ∧ Bounded finish g ∧ [(parent.val,true)] ∈ g ∧
      finish ≤ arena+2*pairOnlyArena ws.length k cap ∧
      e.cost ≤ 2*leafReplayCost ws.length k cap w+4 := by
  dsimp only
  obtain ⟨a,f₁,l,av,bf,left,ag,ac⟩ := emitSourceLeafBelow cert ws depth false truth zeroId hi arena w space positive
    one z small hf flags layer
  obtain ⟨b,f₂,r,bv,bg,right,bgates,bc⟩ := emitSourceLeafBelow cert ws depth true truth zeroId hi a w
    (Nat.le_trans space av) positive (l.keep _ one) (l.keep _ z)
    (fun j hj => Nat.lt_of_lt_of_le (small j hj) av) bf flags (layer.retain l.keep)
  let pre := l.append r
  let state := layer.checked.retain pre.keep
  obtain ⟨g,t,unit,tc⟩ := emitParentBelow (fun i => (flags i).val) parent.val state.bounded state.noWrap
    (r.keep _ left) right state.sumParent
  obtain ⟨out,p,bo,pc,inc⟩ := t.keepArena bg
  have lim : parent.val < b :=
    Nat.lt_of_lt_of_le parent.isLt (Nat.le_trans layer.upperCap (Nat.le_trans space (Nat.le_trans av bv)))
  have yes := inc _ unit (by intro j hj; rw [List.mem_singleton.mp hj]; exact lim)
  refine ⟨b,out,pre.append (.batch p .nil),Nat.le_trans av bv,bo,yes,by omega,?_⟩
  simp only [pre,Emission.costAppend,Emission.cost,Nat.add_zero,pc]
  omega

set_option maxRecDepth 8192 in
/-- Full source-backed nonoverflow subproof. Its adaptive descent uses
    only real compare flags and the terminal cap follows from the
    original affine disjointness via the physical leaf fold. -/
theorem emitSourceNonOverflow (cert : Affine.Certificate n original) (ws : List Nat) (u : Nat)
    (depth : ws.length+(u+1) = n) (truth zero : Fin arena)
    (one : [(truth.val,true)] ∈ f) (z : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < arena) (hf : Bounded arena f) (parent : Fin pA) (flags : Fin 8 → Fin arena)
    {terms : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sums : SplitCount mA (stageWordWidth n cert.flats.length)}
    (layer : CertificateFlaggedLayer f loA mA pA arena ws u (stageWordWidth n cert.flats.length)
      (cert.flats.map (Affine.stagePlan n u)) terms sums truth.val zero.val parent.val (fun i => (flags i).val)) :
    let w := stageWordWidth n cert.flats.length
    let k := cert.flats.length
    let c := rectangleCap cert.flats
    ∃ finish g, ∃ e : Emission f g, arena ≤ finish ∧ Bounded finish g ∧ [(parent.val,true)] ∈ g ∧
      finish ≤ arena+capAdaptiveGates cert.flats n w u ws.length+2*pairOnlyArena (ws.length+u) k c ∧
      e.cost ≤ capAdaptiveSteps cert.flats n w u ws.length+2*leafReplayCost (ws.length+u) k c w+5 := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  let k := cert.flats.length
  let c := rectangleCap cert.flats
  obtain ⟨lo,m,p,hi,tail,ts,ss,bottom,bs,g,first,le,bg,len,rest,terminal,link,space,tc⟩ :=
    emitAdaptiveBoundaryChain cert ws u depth truth zero one z small hf parent flags layer
  have bottomDepth : tail.length+1 = n := by omega
  have pos : 0 < w := (stageWordWidthSafe n cert.flats.length 0 (Nat.zero_le _)).1
  obtain ⟨finish,out,second,growth,bo,unit,stepSpace,stepCost⟩ :=
    emitTerminalBelow cert tail bottomDepth truth.val zero.val hi hi w (Nat.le_refl _) pos
      (first.keep _ one) (first.keep _ z) rest bg bottom bs terminal
  have frame : ∃ k, ∃ e : Trace out k, [(parent.val,true)] ∈ k ∧ e.cost ≤ 1 := by
    rcases link with equal|edge
    · exact ⟨out,.nil,equal ▸ unit,by simp [Trace.cost]⟩
    · let t : Trace out ([(parent.val,true)]::out) := .res (s := true) unit (second.keep _ edge) .nil
      exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩
  obtain ⟨final,r,one',rp⟩ := frame
  obtain ⟨safe,q,bq,qp,inc⟩ := r.keepArena bo
  have earlier : parent.val < finish := Nat.lt_of_lt_of_le parent.isLt
    (Nat.le_trans layer.upperCap (Nat.le_trans le growth))
  have yes := inc _ one' (by intro j hm; rw [List.mem_singleton.mp hm]; exact earlier)
  refine ⟨finish,safe,first.append (second.append (.batch q .nil)),Nat.le_trans le growth,bq,yes,?_,?_⟩
  · rw [len] at stepSpace
    change finish ≤ arena+capAdaptiveGates cert.flats n w u ws.length+2*pairOnlyArena (ws.length+u) k c
    change hi ≤ arena+capAdaptiveGates cert.flats n w u ws.length at space
    change finish ≤ hi+2*pairOnlyArena (ws.length+u) k c at stepSpace
    omega
  · simp only [Emission.costAppend,Emission.cost,Nat.add_zero,qp]
    rw [len] at stepCost
    change first.cost+(second.cost+r.cost) ≤ capAdaptiveSteps cert.flats n w u ws.length+
      2*leafReplayCost (ws.length+u) k c w+5
    change first.cost ≤ capAdaptiveSteps cert.flats n w u ws.length at tc
    change second.cost ≤ 2*leafReplayCost (ws.length+u) k c w+4 at stepCost
    omega

end HittingXor.ER
