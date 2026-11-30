import HittingXor.CapSaturation
import HittingXor.FixedBranches
import HittingXor.FullWordTransport

namespace HittingXor.ER

theorem WordUnits.keepArena (p : WordUnits f ids bits)
    (limited : ∀ j ∈ ids, j < n)
    (keep : ∀ c ∈ f, (∀ d ∈ c, d.1 < n) → c ∈ g) :
    WordUnits g ids bits := by
  induction p with
  | nil => exact .nil
  | @cons i b is bs pair _ ih =>
    refine .cons (keep _ pair ?_) (ih (fun j hj => limited _ (List.mem_cons_of_mem _ hj)))
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact limited _ (List.mem_cons_self ..)

def saturateNextGates (flats : List Affine.System) (n w d u : Nat) : Nat :=
  let src := flats.map (Affine.stagePlan n u)
  2*fixedBranchArena n w d u flats+(src.map (sourceTermGates (d+1) w)).sum+71*w+src.length*(121*w)

def saturateNextSteps (flats : List Affine.System) (n w d u : Nat) : Nat :=
  let src := flats.map (Affine.stagePlan n u)
  let old := flats.map (Affine.stagePlan n (u+1))
  2*fixedBranchCost n w d u flats+(src.map (sourceTermCost (d+1) w)).sum+
    21001+213396859*w+src.length*(256+522234460*w)+2*capAdjacentCost old d w

set_option maxRecDepth 8192 in
/-- Derive the next full original-coordinate boundary, verifying both
    child caps by their source-backed adaptive subproofs. Every unit in
    the new full word names the original physical parent output. -/
theorem emitOriginalSaturationStep (cert : Affine.Certificate n original)
    (ws : List Nat) (input : Nat) (u : Nat) (depth : ws.length+(u+2) = n)
    (truth zero : Fin arena) (one : [(truth.val,true)] ∈ f) (z : [(zero.val,false)] ∈ f)
    (orig : input < loA) (oldOne : truth.val < loA) (oldZero : zero.val < loA)
    (small : ∀ i ∈ ws, i < arena) (hf : Bounded arena f) (oldRange : hiA ≤ arena)
    (flagsA : Fin 8 → Fin hiA) {terms : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sums : SplitCount mA (stageWordWidth n cert.flats.length)}
    (layer : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) (stageWordWidth n cert.flats.length)
      (cert.flats.map (Affine.stagePlan n (u+1))) terms sums truth.val zero.val parentA
      (fun i => (flagsA i).val))
    (full : WordUnits f sums.parent.raw (capacityBits (stageWordWidth n cert.flats.length) (u+2))) :
    let w := stageWordWidth n cert.flats.length
    ∃ begin m p hi, ∃ ts : List (SourceCountTerm m w), ∃ next : SplitCount m w,
      ∃ parent : Fin p, ∃ flags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      arena ≤ begin ∧ Bounded hi g ∧
      CertificateFlaggedLayer g begin m p hi (input::ws) u w
        (cert.flats.map (Affine.stagePlan n u)) ts next truth.val zero.val parent.val (fun i => (flags i).val) ∧
      WordUnits g next.parent.raw (capacityBits w (u+1)) ∧
      hi ≤ arena+saturateNextGates cert.flats n w ws.length u ∧
      e.cost ≤ saturateNextSteps cert.flats n w ws.length u := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  let src := cert.flats.map (Affine.stagePlan n u)
  let oldSrc := cert.flats.map (Affine.stagePlan n (u+1))
  obtain ⟨b,g,t,up,bg,left,gA,tA⟩ :=
    emitFixedBranchBelow cert ws u depth false truth zero one z oldOne oldZero small hf oldRange flagsA layer
  obtain ⟨c,g',r,grow,g1,right,gB,tB⟩ :=
    emitFixedBranchBelow cert ws u depth true (wordUp up truth) (wordUp up zero)
      (t.keep _ one) (t.keep _ z) oldOne oldZero (fun i h => Nat.lt_of_lt_of_le (small i h) up) bg
      (Nat.le_trans oldRange up) flagsA (layer.retain t.keep)
  let pre := t.append r
  let withCaps := layer.retain pre.keep
  obtain ⟨g'',both,leftWord,rightWord,bc⟩ := withCaps.checked.replaySaturation withCaps.witness (pre.keep _ one)
    (pre.keep _ z) (WordUnits.keep full pre.keep) (r.keep _ left) right
  obtain ⟨c₁,capped,capBound,cc,capKeep⟩ := both.keepArena g1
  have limA : mA ≤ c := Nat.le_trans layer.lowerParent
    (Nat.le_trans layer.upperCap (Nat.le_trans oldRange (Nat.le_trans up grow)))
  have fullL := leftWord.keepArena (fun i h => Nat.lt_of_lt_of_le (sums.left.rawBound i h) limA) capKeep
  have fullR := rightWord.keepArena (fun i h => Nat.lt_of_lt_of_le (sums.right.rawBound i h) limA) capKeep
  let first := pre.append (.batch capped .nil)
  have aLe : arena ≤ c := Nat.le_trans up grow
  have forward : ∀ j ∈ input::ws, j < c := by
    intro j h
    rcases List.mem_cons.mp h with rfl|hs
    · have oldLo := layer.lowerCount
      have d1 := layer.lowerParent
      have d2 := layer.upperCap
      omega
    · exact Nat.lt_of_lt_of_le (small _ hs) aLe
  have nextDepth : (input::ws).length+(u+1) = n := by simp only [List.length_cons]; omega
  obtain ⟨m,p,hi,ts,next,parent,flags,g₂,run,b2,nextLayer,ns,nc⟩ :=
    emitFlaggedCertificateBoundary cert (input::ws) u nextDepth (wordUp aLe truth) (wordUp aLe zero)
      (first.keep _ one) (first.keep _ z) forward capBound
  let new := first.append run
  obtain ⟨c₂,x,eq,xc⟩ := linkOriginalFullWords cert.flats ws u input (layer.retain new.keep) nextLayer
    (new.keep _ one) (new.keep _ z) orig (forward _ (List.mem_cons_self ..))
    (WordUnits.keep fullL run.keep) (WordUnits.keep fullR run.keep)
  obtain ⟨g₃,pins,g3,pc,pk⟩ := x.keepArena b2
  have pFit : m ≤ hi := Nat.le_trans nextLayer.lowerParent nextLayer.upperCap
  have output := eq.keepArena (fun j h => Nat.lt_of_lt_of_le (next.parent.rawBound j h) pFit) pk
  let e := new.append (.batch pins .nil)
  refine ⟨c,m,p,hi,ts,next,parent,flags,g₃,e,aLe,g3,nextLayer.retain pins.keep,output,?_,?_⟩
  · simp only [List.length_cons] at ns
    change hi ≤ c+(src.map (sourceTermGates (ws.length+1) w)).sum+71*w+src.length*(121*w) at ns
    change b ≤ arena+fixedBranchArena n w ws.length u cert.flats at gA
    change c ≤ b+fixedBranchArena n w ws.length u cert.flats at gB
    change hi ≤ arena+(2*fixedBranchArena n w ws.length u cert.flats+
      (src.map (sourceTermGates (ws.length+1) w)).sum+71*w+src.length*(121*w))
    omega
  · simp only [e,new,first,pre,Emission.costAppend,Emission.cost,Nat.add_zero,cc,pc]
    simp only [List.length_cons] at nc
    change run.cost ≤ (src.map (sourceTermCost (ws.length+1) w)).sum+
      20993+213392801*w+src.length*(256+522234460*w) at nc
    change both.cost ≤ 4052*w+8 at bc
    change x.cost ≤ 2*capAdjacentCost oldSrc ws.length w+6*w at xc
    change t.cost ≤ fixedBranchCost n w ws.length u cert.flats at tA
    change r.cost ≤ fixedBranchCost n w ws.length u cert.flats at tB
    change t.cost+r.cost+both.cost+run.cost+x.cost ≤
      2*fixedBranchCost n w ws.length u cert.flats+(src.map (sourceTermCost (ws.length+1) w)).sum+
      21001+213396859*w+src.length*(256+522234460*w)+2*capAdjacentCost oldSrc ws.length w
    omega


def originalRunGates (flats : List Affine.System) (n w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,d => saturateNextGates flats n w d j+originalRunGates flats n w j (d+1)

def originalRunSteps (flats : List Affine.System) (n w : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,d => saturateNextSteps flats n w d j+originalRunSteps flats n w j (d+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
/-- Iterate the saturated proof along the actual original variable IDs.
    Unlike adaptive branches, this path keeps only the raw variables in
    the prefix; extension selectors appear solely in the cap subproofs. -/
theorem emitOriginalSaturationRun (cert : Affine.Certificate n original) (ws remaining : List Nat)
    (depth : ws.length+(remaining.length+1) = n) (floor : Nat) (floorLo : floor ≤ loA)
    (truth zero : Fin arena) (rawOne : truth.val < floor) (rawZero : zero.val < floor)
    (one : [(truth.val,true)] ∈ f) (z : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < floor) (todo : ∀ j ∈ remaining, j < floor) (hf : Bounded arena f)
    (parentA : Fin pA) (flagsA : Fin 8 → Fin arena)
    {terms : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sums : SplitCount mA (stageWordWidth n cert.flats.length)}
    (layer : CertificateFlaggedLayer f loA mA pA arena ws remaining.length (stageWordWidth n cert.flats.length)
      (cert.flats.map (Affine.stagePlan n remaining.length)) terms sums truth.val zero.val
      parentA.val (fun i => (flagsA i).val))
    (full : WordUnits f sums.parent.raw (capacityBits (stageWordWidth n cert.flats.length) (remaining.length+1))) :
    let w := stageWordWidth n cert.flats.length
    ∃ lo m p hi, ∃ ts : List (SourceCountTerm m w), ∃ endSums : SplitCount m w,
      ∃ parent : Fin p, ∃ flags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      arena ≤ hi ∧ floor ≤ lo ∧ Bounded hi g ∧
      CertificateFlaggedLayer g lo m p hi (remaining.reverse++ws) 0 w
        (cert.flats.map (Affine.stagePlan n 0)) ts endSums truth.val zero.val parent.val (fun i => (flags i).val) ∧
      WordUnits g endSums.parent.raw (capacityBits w 1) ∧
      hi ≤ arena+originalRunGates cert.flats n w remaining.length ws.length ∧
      e.cost ≤ originalRunSteps cert.flats n w remaining.length ws.length := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  cases remaining with
  | nil =>
    exact ⟨loA,mA,pA,arena,terms,sums,parentA,flagsA,f,.nil,Nat.le_refl _,floorLo,hf,
      layer,full,Nat.le_refl _,Nat.le_refl _⟩
  | cons input rest =>
    have length : ws.length+(rest.length+2) = n := by simpa [Nat.add_assoc] using depth
    have bound : floor ≤ arena := Nat.le_trans floorLo
      (Nat.le_trans layer.lowerCount (Nat.le_trans layer.lowerParent layer.upperCap))
    have bit : input < floor := todo _ (List.mem_cons_self ..)
    obtain ⟨start,m,p,hi,ts,nxt,parent,flags,g,first,startAbove,bg,ready,unit,gc,tc⟩ :=
      emitOriginalSaturationStep cert ws input rest.length length truth zero one z
        (Nat.lt_of_lt_of_le bit floorLo) (Nat.lt_of_lt_of_le rawOne floorLo)
        (Nat.lt_of_lt_of_le rawZero floorLo) (fun j h => Nat.lt_of_lt_of_le (small j h) bound)
        hf (Nat.le_refl _) flagsA layer full
    have pos : arena ≤ hi := Nat.le_trans startAbove
      (Nat.le_trans ready.lowerCount (Nat.le_trans ready.lowerParent ready.upperCap))
    have nextFloor : floor ≤ start := Nat.le_trans bound startAbove
    have nextDepth : (input::ws).length+(rest.length+1) = n := by
      simp only [List.length_cons]
      omega
    have before : ∀ j ∈ input::ws, j < floor := by
      intro j h
      rcases List.mem_cons.mp h with rfl|h
      · exact bit
      · exact small _ h
    obtain ⟨lo,k,q,last,fin,finalCount,bottom,fFlags,out,second,lGrow,lFloor,b,dst,units,bSpace,bCost⟩ :=
      emitOriginalSaturationRun cert (input::ws) rest nextDepth floor nextFloor (wordUp pos truth) (wordUp pos zero)
        rawOne rawZero (first.keep _ one) (first.keep _ z) before
        (fun j h => todo j (List.mem_cons_of_mem _ h)) bg parent flags ready unit
    refine ⟨lo,k,q,last,fin,finalCount,bottom,fFlags,out,first.append second,Nat.le_trans pos lGrow,lFloor,b,?_,units,?_,?_⟩
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using dst
    · simp only [List.length_cons,originalRunGates]
      change hi ≤ arena+saturateNextGates cert.flats n w ws.length rest.length at gc
      change last ≤ hi+originalRunGates cert.flats n w rest.length (ws.length+1) at bSpace
      change last ≤ arena+(saturateNextGates cert.flats n w ws.length rest.length+
        originalRunGates cert.flats n w rest.length (ws.length+1))
      omega
    · rw [Emission.costAppend]
      change first.cost ≤ saturateNextSteps cert.flats n w ws.length rest.length at tc
      change second.cost ≤ originalRunSteps cert.flats n w rest.length (ws.length+1) at bCost
      change first.cost+second.cost ≤ saturateNextSteps cert.flats n w ws.length rest.length+
        originalRunSteps cert.flats n w rest.length (ws.length+1)
      omega
termination_by remaining.length
decreasing_by simp_wf; subst_vars; omega

end HittingXor.ER
