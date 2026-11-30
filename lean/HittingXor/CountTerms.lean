import HittingXor.CountConservation
import HittingXor.TermWordGates

namespace HittingXor.ER

theorem alignedWidthEq (a b : WidthWord base w)
    (eqs : ∀ i : Fin w, EqIn f
      (a.ids[i.val]'(a.length.symm ▸ i.isLt)).val
      (b.ids[i.val]'(b.length.symm ▸ i.isLt)).val) :
    AlignedWires (GuardedWireEq f []) a.raw b.raw := by
  apply alignedFromPairs
  · simp [WidthWord.raw,a.length,b.length]
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    have small : j < w := by simpa [WidthWord.raw,a.length,b.length] using hj
    refine ⟨?_,?_⟩
    · simpa only [List.getElem_zip,WidthWord.raw,List.getElem_map] using (eqs ⟨j,small⟩ false)
    · simpa only [List.getElem_zip,WidthWord.raw,List.getElem_map] using (eqs ⟨j,small⟩ true)

/-- Convert the existing adder-to-parent clause orientation. This does
    not allocate a copy of a term wire or its child-pair adder. -/
theorem SplitCount.emitTermWitness (t : SplitCount base w)
    (hf : Bounded base f) (seed : Nat)
    (real : RealizedRipple f seed (t.left.raw.zip t.right.raw) t.pair.raw t.carry.val)
    (eqs : ∀ i : Fin w, EqIn f
      (t.pair.ids[i.val]'(t.pair.length.symm ▸ i.isLt)).val
      (t.parent.ids[i.val]'(t.parent.length.symm ▸ i.isLt)).val) :
    ∃ g, ∃ e : Emission f g, Bounded base g ∧ t.Witness g seed ∧ e.cost ≤ 2*w := by
  obtain ⟨h,tr,p,tc⟩ := emitAlignedFlip (alignedWidthEq t.pair t.parent eqs)
  obtain ⟨g,trace,bg,c,keep⟩ := tr.keepArena hf
  let em : Emission f g := .batch trace .nil
  refine ⟨g,em,bg,⟨real.mono em.keep,reuseAlignedBounded p keep
    t.parent.rawBound t.pair.rawBound⟩,?_⟩
  simp only [em,Emission.cost,c]
  simpa [WidthWord.raw,t.pair.length] using tc

/-- Package the three actual weighted mask words and the already-emitted
    child-pair adder; all widened words preserve their original IDs. -/
theorem emitWeightedSplitWitness (par left right : WidthWord b w) (seed : Fin b)
    (g : Cnf)
    (hf : Bounded (buildWord (pairWords left right) seed).finish g)
    (gates : ∀ c ∈ (buildWord (pairWords left right) seed).circuit.output [], c ∈ g)
    (eqs : ∀ i : Fin w, EqIn g
      ((buildWord (pairWords left right) seed).sum[i.val]'(by
        rw [(buildWord (pairWords left right) seed).count,pairWordsSize]; exact i.isLt)).val
      (par.ids[i.val]'(par.length.symm ▸ i.isLt)).val) :
    let adder := buildWord (pairWords left right) seed
    ∃ t : SplitCount adder.finish w, ∃ h, ∃ e : Emission g h,
      Bounded adder.finish h ∧
      t.parent.raw = par.raw ∧ t.left.raw = left.raw ∧ t.right.raw = right.raw ∧
      t.Witness h seed.val ∧ e.cost ≤ 2*w := by
  let adder := buildWord (pairWords left right) seed
  have sz : adder.finish = b+11*w := adder.size.trans (by rw [pairWordsSize])
  have up : b ≤ adder.finish := by omega
  let out : WidthWord adder.finish w := ⟨adder.sum,adder.count.trans (pairWordsSize _ _)⟩
  let t : SplitCount adder.finish w := ⟨par.up up,left.up up,right.up up,out,adder.carry⟩
  have Real := (realizedWidthAdder left right seed []).mono gates
  have real : RealizedRipple g seed.val (t.left.raw.zip t.right.raw) t.pair.raw t.carry.val := by
    simpa only [t,WidthWord.rawUp,out,WidthWord.raw,widthWordIdsUp] using Real
  have rel (i : Fin w) : EqIn g
      (t.pair.ids[i.val]'(t.pair.length.symm ▸ i.isLt)).val
      (t.parent.ids[i.val]'(t.parent.length.symm ▸ i.isLt)).val := by
    simpa only [t,out,WidthWord.up,List.getElem_map,wordUp] using eqs i
  obtain ⟨h,e,bh,wit,cost⟩ := t.emitTermWitness hf seed.val real rel
  exact ⟨t,h,e,bh,par.rawUp up,left.rawUp up,right.rawUp up,wit,cost⟩


/-- One pivoted row system supplies a local term of the chronological
    count fold, with exactly the masks described by its boundary emitter. -/
theorem emitPivotSplitTerm (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (truthUnit : [(truth.val,true)] ∈ f) (zeroUnit : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (w shift : Nat) (fits : shift < w) :
    let k := rs.length
    let r := 3*k
    let jobs := 2*k+1
    ∃ mid m, ∃ p : Circuit base mid, ∃ hits : Wiring 3 mid, ∃ z : Fin mid,
      ∃ term : SplitCount m w, ∃ g, ∃ e : Emission f g,
      Bounded m g ∧ base ≤ m ∧ mid ≤ m ∧ m ≤ base+ws.length*(5*r)+r+11*w ∧
      (∀ c ∈ p.output [], c ∈ g) ∧ z.val = zero.val ∧ term.Witness g zero.val ∧
      term.parent.raw = (hitWord w shift z (hits 0)).raw ∧
      term.left.raw = (hitWord w shift z (hits 1)).raw ∧
      term.right.raw = (hitWord w shift z (hits 2)).raw ∧
      (∀ v, v truth.val = true → v zero.val = false →
          p.evaluate v (hits 0).val = Affine.holds (rs.map (Affine.eliminate rs[pivot.val])) (ws.map v) ∧
          ∀ b : Bool, p.evaluate v (hits (branchTag b)).val = Affine.holds rs (b :: ws.map v)) ∧
      RowMask g base mid ws (rs.map (Affine.eliminate rs[pivot.val])) truth.val zero.val (hits 0).val ∧
      (∀ b : Bool, RowMask g base mid ws (rs.map (fun e => Affine.restrict e b))
        truth.val zero.val (hits (branchTag b)).val) ∧
      e.cost ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+
        3*(k*(k+1))+110*k+28+11*w+(2*w)*((77*w+21)*16)+2*w := by
  obtain ⟨mid,m,p,q,hits,z,sum,h,pre,bh,ms,pc,sem,maskDefs,parentMask,childMasks,gates,he,_,shape,hz,eqs⟩ :=
    emitPivotBoundaryTerm ws rs pivot pHead truth zero truthUnit zeroUnit small hf w shift fits
  subst m
  have bounds : base ≤ (buildWord (pairWords (hitWord w shift z (hits 1))
        (hitWord w shift z (hits 2))) z).finish := by
    have a := p.emitCost hf
    have b := (buildWord (pairWords (hitWord w shift z (hits 1))
        (hitWord w shift z (hits 2))) z).size
    omega
  have rel (i : Fin w) : EqIn h
      ((buildWord (pairWords (hitWord w shift z (hits 1)) (hitWord w shift z (hits 2)))
        z).sum[i.val]'(by rw [(buildWord (pairWords (hitWord w shift z (hits 1))
        (hitWord w shift z (hits 2))) z).count,pairWordsSize]; exact i.isLt)).val
      ((hitWord w shift z (hits 0)).ids[i.val]'((hitWord w shift z (hits 0)).length.symm ▸ i.isLt)).val := by
    simpa only [shape] using eqs i
  obtain ⟨term,g,e,bg,pp,ll,rr,wit,cost⟩ :=
    emitWeightedSplitWitness (hitWord w shift z (hits 0)) (hitWord w shift z (hits 1))
      (hitWord w shift z (hits 2)) z h bh gates rel
  refine ⟨mid,_,p,hits,z,term,g,pre.append e,bg,bounds,?_,ms,fun c hc => e.keep _ (maskDefs c hc),hz,hz ▸ wit,pp,ll,rr,sem,?_,?_,?_⟩
  · have z := (buildWord (pairWords (hitWord w shift z (hits 1)) (hitWord w shift z (hits 2))) z).size
    omega
  · exact parentMask.transport e.keep (Nat.le_refl _) (Nat.le_refl _)
  · intro b
    exact (childMasks b).transport e.keep (Nat.le_refl _) (Nat.le_refl _)
  · rw [Emission.costAppend]
    omega


/-- One nonpivoted row system shares the exact same child hit ID, then
    attaches the verified shifted parent term. -/
theorem emitUnpivotedSplitTerm (ws : List Nat) (s : Affine.Summary)
    (hp : Affine.pivot s.rows = none) (truth zero : Fin base) (hz : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) (w : Nat) (fits : s.free+1 < w) :
    let cap := rectangleCap [(Affine.advance s).rows]
    ∃ mid m, ∃ p : Circuit base mid, ∃ hit z : Fin mid, ∃ term : SplitCount m w,
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ base ≤ m ∧ mid ≤ m ∧ m ≤ base+ws.length*(5*cap)+cap+11*w ∧
      (∀ c ∈ p.output [], c ∈ g) ∧ z.val = zero.val ∧ term.Witness g zero.val ∧
      term.parent.raw = (hitWord w (Affine.advance s).free z hit).raw ∧
      term.left.raw = (hitWord w s.free z hit).raw ∧ term.right.raw = (hitWord w s.free z hit).raw ∧
      (∀ v, v truth.val = true → v zero.val = false →
        p.evaluate v hit.val = Affine.holds (Affine.advance s).rows (ws.map v) ∧
        ∀ b : Bool, p.evaluate v hit.val = Affine.holds s.rows (b :: ws.map v)) ∧
      RowMask g base mid ws (Affine.advance s).rows truth.val zero.val hit.val ∧
      (∀ b : Bool, RowMask g base mid ws (s.rows.map (fun e => Affine.restrict e b))
        truth.val zero.val hit.val) ∧
      e.cost ≤ ws.length*(5*cap)+cap+cap*(cap+1)+11*w+(2*w)*((77*w+21)*4)+2*w := by
  obtain ⟨mid,p,hit,z,h,pre,bh,ms,maskDefs,seed,pc,sem,parentMask,childMasks,gates,eqs⟩ :=
    emitUnpivotedBoundaryTerm ws s hp truth zero hz small hf w fits
  let a := hitWord w s.free z hit
  let par := hitWord w (Affine.advance s).free z hit
  let q := buildWord (pairWords a a) z
  have bounds : base ≤ q.finish := by
    have x := p.emitCost hf
    have y := q.size
    omega
  obtain ⟨term,g,e,bg,pp,ll,rr,wit,ec⟩ := emitWeightedSplitWitness par a a z h bh gates eqs
  refine ⟨mid,q.finish,p,hit,z,term,g,pre.append e,bg,bounds,?_,ms,fun c hc => e.keep _ (maskDefs c hc),seed,seed ▸ wit,pp,ll,rr,sem,?_,?_,?_⟩
  · have sz := q.size
    omega
  · exact parentMask.transport e.keep (Nat.le_refl _) (Nat.le_refl _)
  · intro b
    exact (childMasks b).transport e.keep (Nat.le_refl _) (Nat.le_refl _)
  · rw [Emission.costAppend]
    omega

end HittingXor.ER
