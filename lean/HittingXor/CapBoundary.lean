import HittingXor.CapDouble
import HittingXor.CapBranch
import HittingXor.AdjacentCounts

namespace HittingXor.ER

def capPins (w u hi lo : Nat) : List Nat :=
  (capacityBits w u).map (fun b => if b then hi else lo)

@[simp] theorem capPinsLength (w u hi lo : Nat) : (capPins w u hi lo).length = w := by
  simp [capPins]

theorem capPinsBound (w u : Nat) (hi lo : Fin base) :
    ∀ x ∈ capPins w u hi.val lo.val, x < base := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  cases b <;> simp [hi.isLt,lo.isLt]

private theorem pinsUnits (bs : List Bool) (hi lo : Nat)
    (yes : [(hi,true)] ∈ f) (no : [(lo,false)] ∈ f) :
    WordUnits f (bs.map fun b => if b then hi else lo) bs := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => cases b <;> exact .cons (by first | exact no | exact yes) ih

theorem capPinsUnits (w u hi lo : Nat) (yes : [(hi,true)] ∈ f) (no : [(lo,false)] ∈ f) :
    WordUnits f (capPins w u hi lo) (capacityBits w u) := pinsUnits _ _ _ yes no

private theorem getLastDReplicate (w : Nat) (bit : Bool) (fallback : Bool) :
    (List.replicate (w+1) bit).getLastD fallback = bit := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simpa [List.replicate_succ,List.getLastD,List.getLast?_cons] using ih

theorem capBitsLastClear (w u : Nat) (fit : u+1 < w) :
    (capacityBits w u).getLastD false = false := by
  induction w generalizing u with
  | zero => omega
  | succ w ih =>
    cases u with
    | zero =>
      cases w with
      | zero => omega
      | succ w =>
        change (true :: List.replicate (w+1) false).getLastD false = false
        have h := getLastDReplicate w false false
        simpa [List.replicate_succ,List.getLastD,List.getLast?_cons] using h
    | succ u =>
      have h := ih u (by omega)
      cases w with
      | zero => omega
      | succ w =>
        cases u <;> simp [capacityBits,List.getLastD,List.getLast?_cons] at h ⊢ <;> exact h

def capTriples (a b c : List Nat) : List (Nat × Nat × Nat) :=
  ((a.zip b).zip c).map (fun (ab,c) => (ab.1,ab.2,c))

theorem capTriplesAB (a b c : List Nat) (h : (a.zip b).length ≤ c.length) :
    (capTriples a b c).map (fun x => (x.1,x.2.1)) = a.zip b := by
  simpa only [capTriples,List.map_map,Function.comp_def] using List.map_fst_zip (a.zip b) c h

private theorem capTriplesC (a b c : List Nat) (h : c.length ≤ (a.zip b).length) :
    (capTriples a b c).map (fun x => x.2.2) = c := by
  simpa only [capTriples,List.map_map,Function.comp_def] using List.map_snd_zip (a.zip b) c h

theorem capTriplesALeft (a b c : List Nat) (h : a.length = b.length) :
    (capTriples a b c).map (fun x => ((x.1,true),(x.2.2,true))) =
      (a.map fun x => (x,true)).zip (c.map fun x => (x,true)) := by
  have first : (a.zip b).map (fun x => (x.1,true)) = a.map (fun x => (x,true)) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map fun x => (x,true)) (List.map_fst_zip a b (by omega))
  rw [← first,List.zip_map]
  simp only [capTriples,List.map_map,Function.comp_def,Prod.map]
  rfl

theorem capTriplesBRight (a b c : List Nat) (h : a.length = b.length) :
    (capTriples a b c).map (fun x => ((x.2.1,true),(x.2.2,true))) =
      (b.map fun x => (x,true)).zip (c.map fun x => (x,true)) := by
  have first : (a.zip b).map (fun x => (x.2,true)) = b.map (fun x => (x,true)) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map fun x => (x,true)) (List.map_snd_zip a b (by omega))
  rw [← first,List.zip_map]
  simp only [capTriples,List.map_map,Function.comp_def,Prod.map]
  rfl

theorem capTriplesBound (a b c : List Nat)
    (ha : ∀ i ∈ a, i < base) (hb : ∀ i ∈ b, i < base) (hc : ∀ i ∈ c, i < base) :
    ∀ p ∈ capTriples a b c, p.1 < base ∧ p.2.1 < base ∧ p.2.2 < base := by
  intro p hp
  obtain ⟨⟨⟨x,y⟩,z⟩,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨xy,zMem⟩ := List.of_mem_zip mem
  obtain ⟨xr,yr⟩ := List.of_mem_zip xy
  exact ⟨ha _ xr, hb _ yr,hc _ zMem⟩

theorem capTripleLength (a b c : List Nat) (ha : a.length = w) (hb : b.length = w)
    (hc : c.length = w) : (capTriples a b c).length = w := by
  simp [capTriples,ha,hb,hc,Nat.min_self]

theorem capDoubleUnits (a b c : List Nat) (bs : List Bool)
    (fit : c.length ≤ (a.zip b).length)
    (pins : WordUnits f c bs) :
    AlignedWires (fun (x : Nat × Nat) bit =>
        [(x.1,bit)] ∈ f ∧ [(x.2,bit)] ∈ f)
      ((capTriples a b c).map (fun x => (x.2.2,x.2.2))) bs := by
  have e := congrArg (List.map (fun j => (j,j))) (capTriplesC a b c fit)
  simp only [List.map_map,Function.comp_def] at e
  rw [e]
  simpa using pins.map (S := fun (x : Nat × Nat) bit => [(x.1,bit)] ∈ f ∧ [(x.2,bit)] ∈ f)
    (fun x => (x,x)) id (fun _ _ h => ⟨h,h⟩)


/-- The comparisons retained by one physical count boundary. The
    comparison intervals remain separate even when their inputs alias. -/
structure BoundaryFlags (f : Cnf) (lo mid hi w u : Nat) (s : SplitCount lo w)
    (truth lowPin parent : Nat) (flags : Fin 8 → Nat) : Prop where
  rawRun : BoundedRipple f mid hi (fun i => if boundedSeed i then truth else lowPin)
    (capTriples s.left.raw s.right.raw (capPins w u truth lowPin)) flags
  parentRun : CapRipple f lo mid truth
    ((s.parent.raw.map fun x => (x,true)).zip ((capPins w (u+1) truth lowPin).map fun x => (x,true))) parent
  leftRun : CapRipple f mid hi truth
    ((s.left.raw.map fun x => (x,true)).zip ((capPins w u truth lowPin).map fun x => (x,true))) (flags 2)
  rightRun : CapRipple f mid hi truth
    ((s.right.raw.map fun x => (x,true)).zip ((capPins w u truth lowPin).map fun x => (x,true))) (flags 3)
  sumParent : [(flags 4,false),(parent,true)] ∈ f
  noWrap : [(flags 1,false)] ∈ f
  bounded : [(flags 1,true),(flags 2,false),(flags 3,false),(flags 4,true)] ∈ f
  saturationLeft : [(flags 1,true),(flags 2,false),(flags 3,false),(flags 5,false),(flags 6,true)] ∈ f
  saturationRight : [(flags 1,true),(flags 2,false),(flags 3,false),(flags 5,false),(flags 7,true)] ∈ f

theorem BoundaryFlags.retain (p : BoundaryFlags f lo mid hi w u s truth zero parent flags)
    (keep : ∀ c ∈ f, c ∈ g) : BoundaryFlags g lo mid hi w u s truth zero parent flags :=
  ⟨p.rawRun.retain keep (Nat.le_refl _) (Nat.le_refl _),p.parentRun.retain keep (Nat.le_refl _) (Nat.le_refl _),
    p.leftRun.retain keep (Nat.le_refl _) (Nat.le_refl _),
    p.rightRun.retain keep (Nat.le_refl _) (Nat.le_refl _),
    keep _ p.sumParent,keep _ p.noWrap,keep _ p.bounded,keep _ p.saturationLeft,keep _ p.saturationRight⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Generate the capped flags directly from an already-emitted exact
    source count boundary. All cap bits are shared Boolean pins. -/
theorem emitBoundaryFlags (s : SplitCount base w) (u : Nat) (fit : u+1 < w)
    (truth zero : Fin base) (one : [(truth.val,true)] ∈ f) (z : [(zero.val,false)] ∈ f)
    (sums : s.Witness f zero.val) (hf : Bounded base f) :
    ∃ mid hi, ∃ parent : Fin mid, ∃ flags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      mid = base+7*w ∧ hi = mid+53*w ∧ Bounded hi g ∧
      BoundaryFlags g base mid hi w u s truth.val zero.val parent.val (fun i => (flags i).val) ∧
      e.cost ≤ 20986+213392711*w := by
  let cap := capPins w u truth.val zero.val
  let upper := capPins w (u+1) truth.val zero.val
  let triples := capTriples s.left.raw s.right.raw cap
  have aL : s.left.raw.length = w := by simp [WidthWord.raw,s.left.length]
  have bL : s.right.raw.length = w := by simp [WidthWord.raw,s.right.length]
  have pL : s.parent.raw.length = w := by simp [WidthWord.raw,s.parent.length]
  have cL : cap.length = w := capPinsLength _ _ _ _
  have uL : upper.length = w := capPinsLength _ _ _ _
  have iL : (s.parent.raw.zip upper).length = w := by simp [List.length_zip,pL,uL]
  have tL : triples.length = w := capTripleLength _ _ _ aL bL cL
  have pos : 0 < w := by omega
  have col : triples ≠ [] := by
    intro e
    rw [e] at tL
    exact Nat.ne_of_gt pos tL.symm
  have used : triples.map (fun x => (x.1,x.2.1)) = s.left.raw.zip s.right.raw :=
    capTriplesAB _ _ _ (by simp only [List.length_zip,aL,bL,cL,Nat.min_self,Nat.le_refl])
  obtain ⟨mid,cmp,parent,idSize,cmpRun⟩ := emitCapRipple (s.parent.raw.zip upper) truth
    (fun pair pm => by
      obtain ⟨h,k⟩ := List.of_mem_zip pm
      exact ⟨s.parent.rawBound _ h,capPinsBound w (u+1) truth zero _ k⟩) f
  rw [iL] at idSize
  let emitCmp := cmp.emit hf
  have midLe : base ≤ mid := by omega
  let pTruth := wordUp midLe truth
  let pZero := wordUp midLe zero
  have inputs : ∀ p ∈ triples, p.1 < mid ∧ p.2.1 < mid ∧ p.2.2 < mid := by
    intro p pm
    obtain ⟨a,b,c⟩ := capTriplesBound s.left.raw s.right.raw cap s.left.rawBound s.right.rawBound
      (capPinsBound w u truth zero) p pm
    exact ⟨by omega,by omega,by omega⟩
  obtain ⟨hi,p,flags,capSize,_,f₁,emitCap,b₁,capRun,capClause,sL,sR,_,cCost⟩ :=
    emitBoundedWords triples col inputs (cmp.outputBound hf) pTruth pZero
      (emitCmp.keep _ one) (emitCmp.keep _ z)
  rw [tL] at capSize cCost
  have parent' : CapRipple f₁ base mid truth.val
      ((s.parent.raw.map fun x => (x,true)).zip (upper.map fun x => (x,true))) parent.val := by
    rw [List.zip_map]
    exact cmpRun.retain emitCap.keep (Nat.le_refl _) (Nat.le_refl _)
  let state : Fin 8 → Nat := fun i => (if boundedSeed i then pTruth else pZero).val
  have r0 : state 0 = zero.val := rfl
  have r1 : state 1 = zero.val := rfl
  have r2 : state 2 = truth.val := rfl
  have r3 : state 3 = truth.val := rfl
  have r4 : state 4 = truth.val := rfl
  have keep : ∀ c ∈ f, c ∈ f₁ := (emitCmp.append emitCap).keep
  have wit : s.Witness f₁ (state 0) := by
    rw [r0]
    exact ⟨sums.1.mono keep,sums.2.mono (fun _ _ h => h.imp_right (fun e b => keep _ (e b)))⟩
  have pins : WordUnits f₁ cap (capacityBits w u) :=
    capPinsUnits w u _ _ (keep _ one) (keep _ z)
  have capWires := capDoubleUnits s.left.raw s.right.raw cap _ (by simp only [List.length_zip,aL,bL,cL,Nat.min_self,Nat.le_refl]) pins
  obtain ⟨f₂,tr,flagEq,finalCarry,tCost⟩ := capRun.alignParentFlag s wit used capWires
    (show [(state 1,false)] ∈ f₁ from by rw [r1]; exact keep _ z) (capPinsUnits w (u+1) _ _ (keep _ one) (keep _ z)) parent'
    (Or.inl r4) (Or.inr (Nat.le_refl _))
  rw [capBitsLastClear w u fit] at finalCarry
  rw [tL] at tCost
  obtain ⟨f₃,safe,b₃,sCost,inc⟩ := tr.keepArena b₁
  have clauses : ∀ c ∈ f₁, c ∈ f₃ :=
    fun c hc => inc c (tr.keep _ hc) (b₁ _ hc)
  have left : CapRipple f₃ mid hi (state 2)
      (triples.map fun x => ((x.1,true),(x.2.2,true))) (flags 2).val :=
    capRun.capLeft.retain clauses (Nat.le_refl _) (Nat.le_refl _)
  have right : CapRipple f₃ mid hi (state 3)
      (triples.map fun x => ((x.2.1,true),(x.2.2,true))) (flags 3).val :=
    capRun.capRight.retain clauses (Nat.le_refl _) (Nat.le_refl _)
  rw [r2,show triples = capTriples s.left.raw s.right.raw cap from rfl,
    capTriplesALeft _ _ _ (aL.trans bL.symm)] at left
  rw [r3,show triples = capTriples s.left.raw s.right.raw cap from rfl,
    capTriplesBRight _ _ _ (aL.trans bL.symm)] at right
  have parentFits : parent.val < hi := Nat.lt_of_lt_of_le parent.isLt (by omega)
  have diff : (flags 4).val ≠ parent.val := by
    obtain ⟨a,b,sa,sb,q⟩ := capRun.capSumAdders
    have aux {F : Cnf} {c d : Nat} {xs : List (Nat×Nat)} {ys : List Lit}
        (q : NegativeSumRipple F c xs ys d) : ys.length = xs.length := by
      induction q <;> simp_all
    have lenA : a.length = w := by rw [aux sa,List.length_map,tL]
    have lenB : b.length = w := by rw [aux sb,List.length_map,tL]
    have nonempty : a.zip b ≠ [] := by
      intro h
      have h' := congrArg List.length h
      simp [List.length_zip,lenA,lenB] at h'
      omega
    have bounds := q.outputRange nonempty
    omega
  have eq : [((flags 4).val,false),(parent.val,true)] ∈ f₂ := by
    rcases flagEq with h|h
    · exact False.elim (diff h)
    · exact h true
  have eq' : [((flags 4).val,false),(parent.val,true)] ∈ f₃ := by
    apply inc _ eq
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact (flags 4).isLt
    · exact parentFits
  have clear : [((flags 1).val,false)] ∈ f₃ :=
    inc _ finalCarry (by intro l hl; rw [List.mem_singleton.mp hl]; exact (flags 1).isLt)
  have raw : BoundedRipple f₃ mid hi (fun i => if boundedSeed i then truth.val else zero.val)
      triples (fun i => (flags i).val) := by
    have key : state = fun i => if boundedSeed i then truth.val else zero.val := by
      funext i
      cases b : boundedSeed i <;> simp [state,b,pTruth,pZero,wordUp]
    rw [← key]
    exact capRun.retain clauses (Nat.le_refl _) (Nat.le_refl _)
  let e := emitCmp.append (emitCap.append (.batch safe .nil))
  refine ⟨mid,hi,parent,flags,f₃,e,idSize,capSize,b₃,
    ⟨raw,parent'.retain clauses (Nat.le_refl _) (Nat.le_refl _),left,right,eq',clear,
      clauses _ capClause,clauses _ sL,clauses _ sR⟩,?_⟩
  have cmpCost := cmp.emitCost hf
  change emitCmp.cost+base = mid at cmpCost
  simp only [e,Emission.costAppend,Emission.cost,Nat.add_zero,sCost]
  omega


theorem SourceCountTerms.keepClauses (p : SourceCountTerms f ws truth z src ts)
    (keep : ∀ c ∈ f, c ∈ g) : SourceCountTerms g ws truth z src ts := by
  induction p with
  | nil => exact .nil
  | cons ev _ ih =>
    obtain ⟨wit,pin,defs,p,l,r,sem,parent,child⟩ := ev
    exact .cons ⟨⟨wit.1.mono keep,wit.2.mono (fun _ _ e => e.imp_right (fun pf b => keep _ (pf b)))⟩,
      pin,fun c h => keep _ (defs _ h),p,l,r,sem,
      parent.transport keep (Nat.le_refl _) (Nat.le_refl _),
      fun b => (child b).transport keep (Nat.le_refl _) (Nat.le_refl _)⟩ ih

/-- Complete physical data for one capped boundary of the original
    certificate. The intervening arenas make it possible to allocate a
    selector between boundaries without changing any retained wire. -/
structure CertificateFlaggedLayer (f : Cnf) (lo m p hi : Nat) (ws : List Nat)
    (u w : Nat) (source : List Affine.Summary) (terms : List (SourceCountTerm m w))
    (sums : SplitCount m w) (truth z parent : Nat) (flags : Fin 8 → Nat) : Prop where
  lowerCount : lo ≤ m
  lowerParent : m ≤ p
  upperCap : p ≤ hi
  termArenas : ∀ t ∈ terms, lo ≤ t.start ∧ t.finish ≤ m
  sources : SourceCountTerms f ws truth z source terms
  witness : sums.Witness f z
  folds : ∀ i, CountRippleFold f lo m z (terms.map (fun t => (t.count.side i).raw))
    (List.replicate w z) (sums.side i).raw
  checked : BoundaryFlags f m p hi w u sums truth z parent flags

theorem CertificateFlaggedLayer.retain
    (layer : CertificateFlaggedLayer f lo m p hi ws u w src terms sums truth z parent flags)
    (keep : ∀ c ∈ f, c ∈ g) :
    CertificateFlaggedLayer g lo m p hi ws u w src terms sums truth z parent flags :=
  ⟨layer.lowerCount,layer.lowerParent,layer.upperCap,layer.termArenas,layer.sources.keepClauses keep,
   ⟨layer.witness.1.mono keep,layer.witness.2.mono (fun _ _ e => e.imp_right (fun h b => keep _ (h b)))⟩,
   fun i => (layer.folds i).mono keep,layer.checked.retain keep⟩

/-- Start from an ordinary affine certificate and emit its actual
    projected counts, the capped word circuits, and all local comparison
    clauses. No metadata or flags are assumed on the certificate input. -/
theorem emitFlaggedCertificateBoundary (cert : Affine.Certificate n original) (ws : List Nat)
    (u : Nat) (depth : ws.length+(u+1) = n) (truth zero : Fin base)
    (one : [(truth.val,true)] ∈ f) (z : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (h : Bounded base f) :
    let w := stageWordWidth n cert.flats.length
    let src := cert.flats.map (Affine.stagePlan n u)
    ∃ m p hi, ∃ terms : List (SourceCountTerm m w), ∃ sums : SplitCount m w,
      ∃ parent : Fin p, ∃ flags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      Bounded hi g ∧
      CertificateFlaggedLayer g base m p hi ws u w src terms sums truth.val zero.val
        parent.val (fun i => (flags i).val) ∧
      hi ≤ base+(src.map (sourceTermGates ws.length w)).sum+71*w+src.length*(121*w) ∧
      e.cost ≤ (src.map (sourceTermCost ws.length w)).sum+20993+213392801*w+
        src.length*(256+522234460*w) := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  let src := cert.flats.map (Affine.stagePlan n u)
  obtain ⟨m,terms,sums,mid,t,hb,ml,mg,ranges,sources,witness,folds,tc⟩ :=
    emitCertificateBoundary cert ws u depth truth zero one z small h
  have safe : u+1 < w := (stageWordWidthSafe n cert.flats.length (u+1) (by omega)).1
  obtain ⟨p,hi,parent,flags,g,r,pSize,kSize,b,physical,rc⟩ :=
    emitBoundaryFlags sums u safe (wordUp ml truth) (wordUp ml zero) (t.keep _ one)
      (t.keep _ z) witness hb
  refine ⟨m,p,hi,terms,sums,parent,flags,g,t.append r,b,?_,?_,?_⟩
  · exact ⟨ml,by omega,by omega,ranges,sources.keepClauses r.keep,
      ⟨witness.1.mono r.keep,witness.2.mono (fun _ _ e => e.imp_right (fun h b => r.keep _ (h b)))⟩,
      fun i => (folds i).mono r.keep,physical⟩
  · change hi ≤ base+(src.map (sourceTermGates ws.length w)).sum+71*w+src.length*(121*w)
    have old : m ≤ base+(src.map (sourceTermGates ws.length w)).sum+11*w+src.length*(121*w) := mg
    omega
  · rw [Emission.costAppend]
    change t.cost+r.cost ≤ (src.map (sourceTermCost ws.length w)).sum+20993+213392801*w+
      src.length*(256+522234460*w)
    have old : t.cost ≤ (src.map (sourceTermCost ws.length w)).sum+90*w+7+
        src.length*(256+522234460*w) := tc
    omega


def capAdjacentCost (src : List Affine.Summary) (prefixLength w : Nat) : Nat :=
  (src.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*prefixLength)).sum
    + singleGuardRippleCost*(src.length*w)+2+3367*w

private theorem widthWordNonempty (x : WidthWord k w) (h : 0 < w) : x.raw ≠ [] := by
  intro e
  have z := congrArg List.length e
  simp [WidthWord.raw,x.length] at z
  omega

set_option maxRecDepth 8192 in
/-- The selected bit between two emitted boundaries identifies a real
    child count with the later parent count and then with its actual flag. -/
theorem linkSelectedBoundaryExternal (flats : List Affine.System) (ws : List Nat) (u : Nat) (sel : Nat) (bit : Bool)
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) w
      (flats.map (Affine.stagePlan n (u+1))) xa sa truth z parentA flagsA)
    (next : CertificateFlaggedLayer f loB mB pB hiB (sel::ws) u w
      (flats.map (Affine.stagePlan n u)) xb sb truth z parentB flagsB)
    (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    (ordered : hiA ≤ loB)
    (firstSafe : sel < loA ∨ hiA ≤ sel) (secondSafe : sel < loB ∨ hiB ≤ sel)
    (positive : 0 < w) :
    ∃ g, ∃ t : Trace f g,
      [(sel,!bit),(parentB,false),(flagsA (if bit then 3 else 2),true)] ∈ g ∧
      t.cost ≤ capAdjacentCost (flats.map (Affine.stagePlan n (u+1))) ws.length w := by
  let a := flats.map (Affine.stagePlan n (u+1))
  let b := flats.map (Affine.stagePlan n u)
  have matchProjection : b.map Affine.advance = a := by
    simp [a,b,List.map_map,Function.comp_def,stagePlanParent]
  have oldSafe : ∀ t ∈ xa, sel < t.start ∨ t.finish ≤ sel := by
    intro t ht
    have range := old.termArenas t ht
    have a := old.upperCap
    have b := old.lowerParent
    rcases firstSafe with v|v
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have newSafe : ∀ t ∈ xb, sel < t.start ∨ t.finish ≤ sel := by
    intro t ht
    have range := next.termArenas t ht
    have a := next.upperCap
    have b := next.lowerParent
    rcases secondSafe with v|v
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have countSafeA : sel < loA ∨ mA ≤ sel := by
    have a := old.lowerParent
    have b := old.upperCap
    exact firstSafe.imp id (fun h => by omega)
  have countSafeB : sel < loB ∨ mB ≤ sel := by
    have a := next.lowerParent
    have b := next.upperCap
    exact secondSafe.imp id (fun h => by omega)
  have oldFlagSafe : sel < pA ∨ hiA ≤ sel := by
    have a := old.lowerParent
    have b := old.lowerCount
    exact firstSafe.imp (fun h => by omega) id
  have newFlagSafe : sel < mB ∨ pB ≤ sel := by
    have a := next.lowerCount
    have b := next.upperCap
    exact secondSafe.imp (fun h => by omega) (fun h => by omega)
  obtain ⟨mid,t,aligned,tc⟩ := emitAdjacentCountAlignment ws sel bit truth z one z0 old.sources
    next.sources matchProjection oldSafe newSafe countSafeA countSafeB (old.folds (branchTag bit))
    (by simpa [SplitCount.side] using next.folds 0)
  let cap := capPins w (u+1) truth z
  have capNonempty : cap ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp [cap] at e
    omega
  have before := old.checked.retain t.keep
  have after := next.checked.retain t.keep
  have ahead : hiA ≤ mB := Nat.le_trans ordered next.lowerCount
  have pose (side : WidthWord mA w) : side.raw.length = w := by simp [WidthWord.raw,side.length]
  have lengthXA : xa.length = a.length := old.sources.lengthEq
  rw [lengthXA] at tc
  change t.cost ≤
    (a.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum
    + singleGuardRippleCost*(a.length*w) at tc
  have samePin : GuardedWireEq mid [(sel,!bit)] truth truth := Or.inl rfl
  cases bit with
  | false =>
    have align : AlignedWires (GuardedWireEq mid [(sel,true)]) sa.left.raw sb.parent.raw := by
      simpa [SplitCount.side,branchTag] using aligned
    obtain ⟨g,r,e,rc⟩ := emitSelectedCapFlag sa.left.raw sb.parent.raw cap sel false
      before.leftRun after.parentRun (Or.inl ahead) ⟨oldFlagSafe,newFlagSafe⟩ align samePin
      ⟨widthWordNonempty _ positive,widthWordNonempty _ positive,capNonempty⟩
    exact ⟨g,t.thenDo r,e,by
      rw [Trace.costThen]
      rw [pose] at rc
      change t.cost+r.cost ≤ capAdjacentCost a ws.length w
      unfold capAdjacentCost
      omega⟩
  | true =>
    have align : AlignedWires (GuardedWireEq mid [(sel,false)]) sa.right.raw sb.parent.raw := by
      simpa [SplitCount.side,branchTag] using aligned
    obtain ⟨g,r,e,rc⟩ := emitSelectedCapFlag sa.right.raw sb.parent.raw cap sel true
      before.rightRun after.parentRun (Or.inl ahead) ⟨oldFlagSafe,newFlagSafe⟩ align samePin
      ⟨widthWordNonempty _ positive,widthWordNonempty _ positive,capNonempty⟩
    exact ⟨g,t.thenDo r,e,by
      rw [Trace.costThen]
      rw [pose] at rc
      change t.cost+r.cost ≤ capAdjacentCost a ws.length w
      unfold capAdjacentCost
      omega⟩


theorem linkSelectedBoundary (flats : List Affine.System) (ws : List Nat) (u : Nat) (sel : Nat) (bit : Bool)
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) w
      (flats.map (Affine.stagePlan n (u+1))) xa sa truth z parentA flagsA)
    (next : CertificateFlaggedLayer f loB mB pB hiB (sel::ws) u w
      (flats.map (Affine.stagePlan n u)) xb sb truth z parentB flagsB)
    (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    (between : hiA ≤ sel ∧ sel < loB) (positive : 0 < w) :
    ∃ g, ∃ t : Trace f g,
      [(sel,!bit),(parentB,false),(flagsA (if bit then 3 else 2),true)] ∈ g ∧
      t.cost ≤ capAdjacentCost (flats.map (Affine.stagePlan n (u+1))) ws.length w :=
  linkSelectedBoundaryExternal flats ws u sel bit old next one z0
    (Nat.le_of_lt (Nat.lt_of_le_of_lt between.1 between.2)) (Or.inr between.1) (Or.inl between.2) positive

theorem linkAdaptiveBoundaries (flats : List Affine.System) (ws : List Nat) (u sel : Nat)
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) w
      (flats.map (Affine.stagePlan n (u+1))) xa sa truth z parentA flagsA)
    (next : CertificateFlaggedLayer f loB mB pB hiB (sel::ws) u w
      (flats.map (Affine.stagePlan n u)) xb sb truth z parentB flagsB)
    (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    (between : hiA ≤ sel ∧ sel < loB) (positive : 0 < w)
    (active : [(sel,false),(flagsA 2,true)] ∈ f)
    (inactive : [(sel,true),(flagsA 2,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(parentB,false),(parentA,true)] ∈ g ∧
      t.cost ≤ 2*capAdjacentCost (flats.map (Affine.stagePlan n (u+1))) ws.length w+21 := by
  obtain ⟨g,p,l,pc⟩ := linkSelectedBoundary flats ws u sel false old next one z0 between positive
  obtain ⟨g',q,r,qc⟩ := linkSelectedBoundary flats ws u sel true
    (old.retain p.keep) (next.retain p.keep) (p.keep _ one) (p.keep _ z0) between positive
  let pre := p.thenDo q
  let verified := old.checked.retain pre.keep
  obtain ⟨out,t,link,tc⟩ := emitCopiedAdaptiveCapEdge flagsA sel parentA parentB verified.bounded
    verified.noWrap verified.sumParent (pre.keep _ active) (pre.keep _ inactive) (q.keep _ l) r
  exact ⟨out,pre.thenDo t,link,by simp only [pre,Trace.costThen]; omega⟩


/-- A full adaptive transition emitted from the ordinary certificate.
    The new coordinate is a definitional copy of the old cap flag. Both
    guard polarities link through the actual newly emitted count boundary. -/
theorem emitAdaptiveBoundaryStep (cert : Affine.Certificate n original) (ws : List Nat) (u : Nat)
    (depth : ws.length+(u+2) = n) (truth zero : Fin hiA)
    (one : [(truth.val,true)] ∈ f) (z0 : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < hiA) (h : Bounded hiA f)
    (parentA : Fin pA) (flagsA : Fin 8 → Fin hiA)
    {xa : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sa : SplitCount mA (stageWordWidth n cert.flats.length)}
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1)
      (stageWordWidth n cert.flats.length) (cert.flats.map (Affine.stagePlan n (u+1)))
      xa sa truth.val zero.val parentA.val (fun i => (flagsA i).val)) :
    let w := stageWordWidth n cert.flats.length
    let source := cert.flats.map (Affine.stagePlan n u)
    ∃ m p hi, ∃ terms : List (SourceCountTerm m w), ∃ sums : SplitCount m w,
      ∃ parent : Fin p, ∃ flags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      Bounded hi g ∧
      CertificateFlaggedLayer g (hiA+1) m p hi (hiA::ws) u w source terms sums truth.val zero.val
        parent.val (fun i => (flags i).val) ∧
      [(parent.val,false),(parentA.val,true)] ∈ g ∧
      hi ≤ hiA+1+(source.map (sourceTermGates (ws.length+1) w)).sum+71*w+source.length*(121*w) ∧
      e.cost ≤ (source.map (sourceTermCost (ws.length+1) w)).sum+21016+213392801*w+
        source.length*(256+522234460*w)+
        2*capAdjacentCost (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  let source := cert.flats.map (Affine.stagePlan n u)
  obtain ⟨mid,t,b,active,inactive,tc⟩ := emitSelectorCopy h (flagsA 2)
  let ht : Fin (hiA+1) := wordUp (Nat.le_succ _) truth
  let hz : Fin (hiA+1) := wordUp (Nat.le_succ _) zero
  have levels : (hiA::ws).length+(u+1) = n := by simp only [List.length_cons]; omega
  have sourcesSmall : ∀ j ∈ hiA::ws, j < hiA+1 := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (small _ hj) (Nat.lt_succ_self _)
  obtain ⟨m,p,hi,terms,sums,parent,flags,g,run,bg,layer,sz,rc⟩ :=
    emitFlaggedCertificateBoundary cert (hiA::ws) u levels ht hz
      (t.keep _ one) (t.keep _ z0) sourcesSmall b
  let pre := t.append run
  have old' := old.retain pre.keep
  have pos : 0 < w := by
    have m := (stageWordWidthSafe n cert.flats.length 0 (Nat.zero_le _)).1
    exact m
  obtain ⟨g',tr,edge,ec⟩ := linkAdaptiveBoundaries cert.flats ws u hiA old' layer
    (pre.keep _ one) (pre.keep _ z0) ⟨Nat.le_refl _,Nat.lt_succ_self _⟩ pos
    (run.keep _ active) (run.keep _ inactive)
  obtain ⟨f',boundedStep,bf,bc,inc⟩ := tr.keepArena bg
  have keep : ∀ c ∈ g, c ∈ f' := fun c hc => inc _ (tr.keep _ hc) (bg _ hc)
  have parentUpper : p ≤ hi := layer.upperCap
  have oldUpper : pA ≤ hi := by
    have earlier := old.upperCap
    have count := layer.lowerCount
    have mid := layer.lowerParent
    omega
  have good : [(parent.val,false),(parentA.val,true)] ∈ f' := by
    apply inc _ edge
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Nat.lt_of_lt_of_le parent.isLt parentUpper
    · exact Nat.lt_of_lt_of_le parentA.isLt oldUpper
  let e := pre.append (.batch boundedStep .nil)
  refine ⟨m,p,hi,terms,sums,parent,flags,f',e,bf,layer.retain keep,good,?_,?_⟩
  · simpa only [List.length_cons] using sz
  · simp only [e,pre,Emission.costAppend,Emission.cost,Nat.add_zero,bc]
    simp only [List.length_cons] at rc
    change t.cost+run.cost+tr.cost ≤ (source.map (sourceTermCost (ws.length+1) w)).sum+
      21016+213392801*w+source.length*(256+522234460*w)+
      2*capAdjacentCost (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w
    change run.cost ≤ (source.map (sourceTermCost (ws.length+1) w)).sum+20993+
      213392801*w+source.length*(256+522234460*w) at rc
    change tr.cost ≤ 2*capAdjacentCost (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w+21 at ec
    omega

end HittingXor.ER
