import HittingXor.SourceLeaf

namespace HittingXor.ER

def fixedBranchArena (n w d u : Nat) (flats : List Affine.System) : Nat :=
  let src := flats.map (Affine.stagePlan n u)
  (src.map (sourceTermGates (d+1) w)).sum+71*w+src.length*(121*w)+
    capAdaptiveGates flats n w u (d+1)+2*pairOnlyArena (d+1+u) flats.length (rectangleCap flats)

def fixedBranchCost (n w d u : Nat) (flats : List Affine.System) : Nat :=
  let src := flats.map (Affine.stagePlan n u)
  let old := flats.map (Affine.stagePlan n (u+1))
  (src.map (sourceTermCost (d+1) w)).sum+21000+213392801*w+src.length*(256+522234460*w)+
    capAdjacentCost old d w+capAdaptiveSteps flats n w u (d+1)+
      2*leafReplayCost (d+1+u) flats.length (rectangleCap flats) w

set_option maxRecDepth 8192 in
/-- Establish nonoverflow of an actual physical old child by proving
    it under the corresponding fixed Boolean pin. The old boundary
    remains shared; the adaptive suffix starts at the new parent. -/
theorem emitFixedBranchBelow (cert : Affine.Certificate n original) (ws : List Nat)
    (u : Nat) (depth : ws.length+(u+2) = n) (bit : Bool)
    (truth zero : Fin arena) (one : [(truth.val,true)] ∈ f) (z0 : [(zero.val,false)] ∈ f)
    (trueOld : truth.val < loA) (zeroOld : zero.val < loA)
    (small : ∀ i ∈ ws, i < arena) (hf : Bounded arena f) (oldEnd : hiA ≤ arena)
    (flagsA : Fin 8 → Fin hiA)
    {terms : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sums : SplitCount mA (stageWordWidth n cert.flats.length)}
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) (stageWordWidth n cert.flats.length)
      (cert.flats.map (Affine.stagePlan n (u+1))) terms sums truth.val zero.val
      parentA (fun i => (flagsA i).val)) :
    let w := stageWordWidth n cert.flats.length
    ∃ finish g, ∃ e : Emission f g, arena ≤ finish ∧ Bounded finish g ∧
      [((flagsA (if bit then 3 else 2)).val,true)] ∈ g ∧
      finish ≤ arena+fixedBranchArena n w ws.length u cert.flats ∧
      e.cost ≤ fixedBranchCost n w ws.length u cert.flats := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  let pin : Fin arena := if bit then truth else zero
  let flag : Nat := (flagsA (if bit then 3 else 2)).val
  let src := cert.flats.map (Affine.stagePlan n u)
  let oldSrc := cert.flats.map (Affine.stagePlan n (u+1))
  have v : [(pin.val,bit)] ∈ f := by cases bit <;> assumption
  have pinOld : pin.val < loA := by cases bit <;> assumption
  have fits : (pin.val::ws).length+(u+1) = n := by simp only [List.length_cons]; omega
  have all : ∀ i ∈ pin.val::ws, i < arena := by
    intro i h
    rcases List.mem_cons.mp h with rfl|t
    · exact pin.isLt
    · exact small _ t
  obtain ⟨m,p,hi,ts,ss,parent,flags,g,first,bg,layer,space,sc⟩ :=
    emitFlaggedCertificateBoundary cert (pin.val::ws) u fits truth zero one z0 all hf
  have pos : 0 < w := (stageWordWidthSafe n cert.flats.length 0 (Nat.zero_le _)).1
  obtain ⟨g',tr,link,tc⟩ := linkSelectedBoundaryExternal cert.flats ws u pin.val bit
    (old.retain first.keep) layer (first.keep _ one) (first.keep _ z0) oldEnd
    (Or.inl pinOld) (Or.inl pin.isLt) pos
  obtain ⟨mid,clean,bm,cc,inc⟩ := tr.keepArena bg
  have up : arena ≤ hi := Nat.le_trans layer.lowerCount (Nat.le_trans layer.lowerParent layer.upperCap)
  have flagFits : flag < hi := Nat.lt_of_lt_of_le (flagsA _).isLt (Nat.le_trans oldEnd up)
  have cleanLink : [(pin.val,!bit),(parent.val,false),(flag,true)] ∈ mid := by
    apply inc _ link
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact Nat.lt_of_lt_of_le pin.isLt up
    · exact Nat.lt_of_lt_of_le parent.isLt layer.upperCap
    · exact flagFits
  let before := first.append (.batch clean .nil)
  obtain ⟨finish,out,second,hiLe,bo,below,gc,ec⟩ :=
    emitSourceNonOverflow cert (pin.val::ws) u fits (wordUp up truth) (wordUp up zero)
      (before.keep _ one) (before.keep _ z0) (fun i h => Nat.lt_of_lt_of_le (all i h) up) bm
      parent flags (layer.retain clean.keep)
  obtain ⟨mid',u',yes,price⟩ := stripUnitPrefix [(pin.val,!bit),(parent.val,false)] [(flag,true)]
    (second.keep _ cleanLink) (by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · simpa [flip] using second.keep _ (before.keep _ v)
      · exact below)
  obtain ⟨g',tail,bt,ct,keep⟩ := u'.keepArena bo
  have good : [(flag,true)] ∈ g' := keep _ yes (by
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact Nat.lt_of_lt_of_le flagFits hiLe)
  refine ⟨finish,g',before.append (second.append (.batch tail .nil)),Nat.le_trans up hiLe,bt,good,?_,?_⟩
  · simp only [List.length_cons] at space gc
    change hi ≤ arena+(src.map (sourceTermGates (ws.length+1) w)).sum+71*w+src.length*(121*w) at space
    change finish ≤ hi+capAdaptiveGates cert.flats n w u (ws.length+1)+
      2*pairOnlyArena (ws.length+1+u) cert.flats.length (rectangleCap cert.flats) at gc
    change finish ≤ arena+fixedBranchArena n w ws.length u cert.flats
    change finish ≤ arena+((src.map (sourceTermGates (ws.length+1) w)).sum+71*w+
      src.length*(121*w)+capAdaptiveGates cert.flats n w u (ws.length+1)+
      2*pairOnlyArena (ws.length+1+u) cert.flats.length (rectangleCap cert.flats))
    omega
  · simp only [before,Emission.costAppend,Emission.cost,Nat.add_zero,cc,ct]
    simp only [List.length_cons] at sc ec
    change first.cost ≤ (src.map (sourceTermCost (ws.length+1) w)).sum+20993+213392801*w+
      src.length*(256+522234460*w) at sc
    change tr.cost ≤ capAdjacentCost oldSrc ws.length w at tc
    change second.cost ≤ capAdaptiveSteps cert.flats n w u (ws.length+1)+
      2*leafReplayCost (ws.length+1+u) cert.flats.length (rectangleCap cert.flats) w+5 at ec
    change u'.cost ≤ 2 at price
    change first.cost+tr.cost+(second.cost+u'.cost) ≤ fixedBranchCost n w ws.length u cert.flats
    change first.cost+tr.cost+(second.cost+u'.cost) ≤
      (src.map (sourceTermCost (ws.length+1) w)).sum+21000+213392801*w+src.length*(256+522234460*w)+
      capAdjacentCost oldSrc ws.length w+capAdaptiveSteps cert.flats n w u (ws.length+1)+
      2*leafReplayCost (ws.length+1+u) cert.flats.length (rectangleCap cert.flats) w
    omega

end HittingXor.ER
