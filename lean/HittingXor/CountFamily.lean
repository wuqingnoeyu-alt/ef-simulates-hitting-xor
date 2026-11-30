import HittingXor.CountTerms

namespace HittingXor.ER

/-- Keep the physical mask definitions and absolute IDs alongside each
    weighted term, so later guarded comparisons can address those gates. -/
structure SourceCountTerm (arena width : Nat) where
  start : Nat
  finish : Nat
  maskNet : Circuit start finish
  rootHit : Fin finish
  childHit : Bool → Fin finish
  zero : Fin finish
  count : SplitCount arena width

def SourceCountTerm.up (t : SourceCountTerm b w) (h : b ≤ k) : SourceCountTerm k w :=
  { t with count := t.count.up h }

def SourceCountTerm.Valid (t : SourceCountTerm b w) (f : Cnf) (ws : List Nat)
    (s : Affine.Summary) (truth zeroId : Nat) : Prop :=
  t.count.Witness f zeroId ∧ t.zero.val = zeroId ∧
  (∀ c ∈ t.maskNet.output [], c ∈ f) ∧
  t.count.parent.raw = (hitWord w (Affine.advance s).free t.zero t.rootHit).raw ∧
  t.count.left.raw = (hitWord w s.free t.zero (t.childHit false)).raw ∧
  t.count.right.raw = (hitWord w s.free t.zero (t.childHit true)).raw ∧
  (∀ v, v truth = true → v zeroId = false →
    t.maskNet.evaluate v t.rootHit.val = Affine.holds (Affine.advance s).rows (ws.map v) ∧
    ∀ bit : Bool, t.maskNet.evaluate v (t.childHit bit).val = Affine.holds s.rows (bit :: ws.map v)) ∧
  RowMask f t.start t.finish ws (Affine.advance s).rows truth zeroId t.rootHit.val ∧
  (∀ bit : Bool, RowMask f t.start t.finish ws (s.rows.map (fun e => Affine.restrict e bit))
    truth zeroId (t.childHit bit).val)

theorem SourceCountTerm.retain (t : SourceCountTerm b w) (le : b ≤ k) (e : Emission f g)
    (h : t.Valid f ws s truth zeroId) : (t.up le).Valid g ws s truth zeroId := by
  obtain ⟨wit,z,defs,p,l,r,sem,parentMask,childMasks⟩ := h
  refine ⟨t.count.retain le e wit,z,fun c hc => e.keep _ (defs c hc),?_,?_,?_,sem,?_,?_⟩
  · simpa only [SourceCountTerm.up,SplitCount.up,WidthWord.rawUp] using p
  · simpa only [SourceCountTerm.up,SplitCount.up,WidthWord.rawUp] using l
  · simpa only [SourceCountTerm.up,SplitCount.up,WidthWord.rawUp] using r

  · exact parentMask.transport e.keep (Nat.le_refl _) (Nat.le_refl _)
  · intro b'
    exact (childMasks b').transport e.keep (Nat.le_refl _) (Nat.le_refl _)

/-- Exact per-term conservative budgets, using only row count, prefix
    depth, bit width, and the source projection's pivot. -/
def sourceTermGates (depth width : Nat) (s : Affine.Summary) : Nat :=
  let r := if (Affine.pivot s.rows).isSome then 3*s.rows.length
    else rectangleCap [(Affine.advance s).rows]
  depth*(5*r)+r+11*width

def sourceTermCost (depth w : Nat) (s : Affine.Summary) : Nat :=
  match Affine.pivot s.rows with
  | none =>
    let cap := rectangleCap [(Affine.advance s).rows]
    depth*(5*cap)+cap+cap*(cap+1)+11*w+(2*w)*((77*w+21)*4)+2*w
  | some _ =>
    let k := s.rows.length
    let r := 3*k
    let jobs := 2*k+1
    depth*(5*r)+r+8*jobs+depth*(jobs*(128*(35*r+21)))+
      3*(k*(k+1))+110*k+28+11*w+(2*w)*((77*w+21)*16)+2*w

theorem emitStageSplitTerm (ws : List Nat) (s : Affine.Summary)
    (truth zero : Fin base) (hTruth : [(truth.val,true)] ∈ f) (hZero : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) (w : Nat)
    (childFits : s.free < w) (parentFits : (Affine.advance s).free < w) :
    ∃ k, ∃ t : SourceCountTerm k w, ∃ g, ∃ e : Emission f g, Bounded k g ∧
      base ≤ k ∧ t.start = base ∧ t.finish ≤ k ∧ k ≤ base + sourceTermGates ws.length w s ∧
      t.Valid g ws s truth.val zero.val ∧ e.cost ≤ sourceTermCost ws.length w s := by
  cases hp : Affine.pivot s.rows with
  | none =>
    have up : s.free+1 < w := by simpa [Affine.advance,hp] using parentFits
    obtain ⟨mid,k,p,hit,z,out,g,e,bg,leb,midLe,sz,defs,zz,wit,a,b,c,sem,parentMask,childMasks,cost⟩ :=
      emitUnpivotedSplitTerm ws s hp truth zero hZero small hf w up
    let term : SourceCountTerm k w := ⟨base,mid,p,hit,fun _ => hit,z,out⟩
    exact ⟨k,term,g,e,bg,leb,rfl,midLe,by simpa [sourceTermGates,hp,Nat.add_assoc] using sz,
      ⟨wit,zz,defs,a,b,c,sem,parentMask,childMasks⟩,by simpa [sourceTermCost,hp] using cost⟩
  | some pivot =>
    obtain ⟨hm,hd⟩ := Affine.pivotSome hp
    obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp hm
    let ix : Fin s.rows.length := ⟨i,hi⟩
    have head : Affine.head s.rows[ix.val] = true := by change Affine.head s.rows[i] = true; rw [same]; exact hd
    obtain ⟨mid,k,p,hits,z,out,g,e,bg,leb,midLe,sz,defs,zz,wit,a,b,c,sem,parentMask,childMasks,cost⟩ :=
      emitPivotSplitTerm ws s.rows ix head truth zero hTruth hZero small hf w s.free childFits
    let term : SourceCountTerm k w :=
      ⟨base,mid,p,hits 0,fun bit => hits (branchTag bit),z,out⟩
    have rootEq : (Affine.advance s).rows = s.rows.map (Affine.eliminate s.rows[ix.val]) := by
      rw [show s.rows[ix.val] = pivot from same]
      simp [Affine.advance,hp]
    refine ⟨k,term,g,e,bg,leb,rfl,midLe,by simpa [sourceTermGates,hp,Nat.add_assoc] using sz,
      ⟨wit,zz,defs,?_,b,c,?_,?_,childMasks⟩,by simpa [sourceTermCost,hp] using cost⟩
    · simpa [term,Affine.advance,hp] using a
    · intro v a b
      rw [rootEq]
      exact sem v a b


    · rw [rootEq]
      exact parentMask

/-- Exactly one emitted term for each source summary, in source order. -/
inductive SourceCountTerms (f : Cnf) (ws : List Nat) (truth zeroId : Nat) :
    List Affine.Summary → List (SourceCountTerm arena width) → Prop
  | nil : SourceCountTerms f ws truth zeroId [] []
  | cons : t.Valid f ws s truth zeroId → SourceCountTerms f ws truth zeroId ss ts →
      SourceCountTerms f ws truth zeroId (s::ss) (t::ts)

theorem SourceCountTerms.retain (h : SourceCountTerms f ws truth zero ss (ts : List (SourceCountTerm b w)))
    (up : b ≤ k) (e : Emission f g) :
    SourceCountTerms g ws truth zero ss (ts.map (fun a => a.up up)) := by
  induction h with
  | nil => exact .nil
  | cons valid _ ih => exact .cons (SourceCountTerm.retain _ up e valid) (ih up)

theorem SourceCountTerms.witnesses
    (h : SourceCountTerms f ws truth zero ss (ts : List (SourceCountTerm b w))) :
    ∀ t ∈ ts, t.count.Witness f zero := by
  induction h with
  | nil => simp
  | cons v _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact v.1
    · exact ih t ht

theorem SourceCountTerms.lengthEq
    (h : SourceCountTerms f ws truth zero ss (ts : List (SourceCountTerm b w))) :
    ts.length = ss.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Traverse actual projected row systems and retain all original mask and
    adder definitions. Empty and zero-row summaries are covered as well. -/
theorem emitStageSplitTerms (ws : List Nat) (ss : List Affine.Summary)
    (truth zero : Fin base) (hTruth : [(truth.val,true)] ∈ f) (hZero : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) (w : Nat)
    (fits : ∀ s ∈ ss, s.free < w ∧ (Affine.advance s).free < w) :
    ∃ k, ∃ ts : List (SourceCountTerm k w), ∃ g, ∃ e : Emission f g,
      Bounded k g ∧ base ≤ k ∧ k ≤ base+(ss.map (sourceTermGates ws.length w)).sum ∧
      (∀ t ∈ ts, base ≤ t.start ∧ t.finish ≤ k) ∧
      SourceCountTerms g ws truth.val zero.val ss ts ∧
      e.cost ≤ (ss.map (sourceTermCost ws.length w)).sum := by
  induction ss generalizing base f with
  | nil => exact ⟨base,[],f,.nil,hf,Nat.le_refl _,by simp,by simp,.nil,by simp [Emission.cost]⟩
  | cons s ss ih =>
    obtain ⟨m,t,h,first,bh,lm,start,endLe,ms,v,c⟩ := emitStageSplitTerm ws s truth zero hTruth hZero small hf w
      (fits s (List.mem_cons_self ..)).1 (fits s (List.mem_cons_self ..)).2
    obtain ⟨k,ts,g,e,bg,lk,ks,ranges,vt,ec⟩ :=
      ih (wordUp lm truth) (wordUp lm zero) (first.keep _ hTruth) (first.keep _ hZero)
        (fun j hj => Nat.lt_of_lt_of_le (small j hj) lm) bh
        (fun x hx => fits x (List.mem_cons_of_mem _ hx))
    refine ⟨k,t.up lk::ts,g,first.append e,bg,by omega,?_,?_,.cons (t.retain lk e v) vt,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨by simp [SourceCountTerm.up,start],Nat.le_trans endLe lk⟩
      · have h := ranges x hx
        exact ⟨Nat.le_trans lm h.1,h.2⟩
    · simp only [List.map_cons,List.sum_cons,Emission.costAppend]
      omega

private theorem stageFreeLe (n unknown : Nat) (rs : Affine.System) :
    (Affine.stagePlan n unknown rs).free ≤ unknown := by
  have z := (Affine.projectionSize unknown ⟨0,rs.map (Affine.reverseRow n)⟩).2
  simpa [Affine.stagePlan] using z

theorem stagePlanParent (n unknown : Nat) (rs : Affine.System) :
    Affine.advance (Affine.stagePlan n unknown rs) = Affine.stagePlan n (unknown+1) rs :=
  (Affine.advanceAtBoundary unknown ⟨0,rs.map (Affine.reverseRow n)⟩).symm

/-- A full source-certificate boundary: build the original certificate's
    child-layer mask family in order, then feed the real weighted words into
    the checked count conservation fold. All source and sum wire IDs survive. -/
theorem emitCertificateBoundary (cert : Affine.Certificate n original) (ws : List Nat)
    (u : Nat) (depth : ws.length+(u+1) = n)
    (truth zero : Fin base) (hTruth : [(truth.val,true)] ∈ f) (hZero : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let w := stageWordWidth n cert.flats.length
    let src := cert.flats.map (Affine.stagePlan n u)
    ∃ k, ∃ ts : List (SourceCountTerm k w), ∃ sums : SplitCount k w, ∃ g, ∃ e : Emission f g,
      Bounded k g ∧ base ≤ k ∧
      k ≤ base+(src.map (sourceTermGates ws.length w)).sum+11*w+src.length*(121*w) ∧
      (∀ t ∈ ts, base ≤ t.start ∧ t.finish ≤ k) ∧
      SourceCountTerms g ws truth.val zero.val src ts ∧ sums.Witness g zero.val ∧
      (∀ i, CountRippleFold g base k zero.val (ts.map (fun t => (t.count.side i).raw))
        (List.replicate w zero.val) (sums.side i).raw) ∧
      e.cost ≤ (src.map (sourceTermCost ws.length w)).sum+90*w+7+
        src.length*(256+522234460*w) := by
  let w := stageWordWidth n cert.flats.length
  let src := cert.flats.map (Affine.stagePlan n u)
  have wfits : n < w := (stageWordWidthSafe n cert.flats.length n (Nat.le_refl _)).1
  have fit (s : Affine.Summary) (hs : s ∈ src) : s.free < w ∧ (Affine.advance s).free < w := by
    obtain ⟨rs,_,rfl⟩ := List.mem_map.mp hs
    have c := stageFreeLe n u rs
    have p := stageFreeLe n (u+1) rs
    rw [stagePlanParent]
    omega
  obtain ⟨m,ts,h,terms,bh,mb,ms,masks,vt,tc⟩ :=
    emitStageSplitTerms ws src truth zero hTruth hZero small hf w fit
  let count := ts.map SourceCountTerm.count
  have witness (s : SplitCount m w) (hs : s ∈ count) : s.Witness h zero.val := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact vt.witnesses t ht
  obtain ⟨k,final,g,fold,ks,bg,fw,each,fc⟩ :=
    emitCountConservation count (wordUp mb zero) bh (terms.keep _ hZero) witness
  have ct : count.length = src.length := by simp [count,vt.lengthEq]
  rw [ct] at ks fc
  let rk : m ≤ k := by omega
  let updated := ts.map (fun t => t.up rk)
  refine ⟨k,updated,final,g,terms.append fold,bg,by omega,?_,?_,vt.retain rk fold,fw,?_,?_⟩
  · change k ≤ base+(src.map (sourceTermGates ws.length w)).sum+11*w+src.length*(121*w)
    omega
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    have h := masks t ht
    exact ⟨h.1,Nat.le_trans h.2 rk⟩
  · intro i
    simpa [updated,count,List.map_map,Function.comp_def,SourceCountTerm.up] using (each i).widen mb (Nat.le_refl _)
  · rw [Emission.costAppend]
    change terms.cost + fold.cost ≤ (src.map (sourceTermCost ws.length w)).sum+90*w+7+
      src.length*(256+522234460*w)
    omega

end HittingXor.ER
