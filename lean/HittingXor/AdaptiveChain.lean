import HittingXor.CapBoundary

namespace HittingXor.ER

def capAdaptiveGates (flats : List Affine.System) (n w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | u+1, d =>
      let ss := flats.map (Affine.stagePlan n u)
      1+(ss.map (sourceTermGates (d+1) w)).sum+71*w+ss.length*(121*w)+capAdaptiveGates flats n w u (d+1)

def capAdaptiveSteps (flats : List Affine.System) (n w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | u+1, d =>
      let ss := flats.map (Affine.stagePlan n u)
      let old := flats.map (Affine.stagePlan n (u+1))
      (ss.map (sourceTermCost (d+1) w)).sum+21016+213392801*w+
      ss.length*(256+522234460*w)+2*capAdjacentCost old d w+
      capAdaptiveSteps flats n w u (d+1)+4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- An arbitrary physical adaptive run from an already emitted boundary
    down to the last one. The single backwards implication reuses the
    actual flags and keeps the full final boundary for the leaf proof. -/
theorem emitAdaptiveBoundaryChain (cert : Affine.Certificate n original) (ws : List Nat) (u : Nat)
    (depth : ws.length+(u+1) = n) (truth zero : Fin arena)
    (one : [(truth.val,true)] ∈ f) (z0 : [(zero.val,false)] ∈ f)
    (small : ∀ i ∈ ws, i < arena) (hf : Bounded arena f)
    (parent : Fin pA) (flagsA : Fin 8 → Fin arena)
    {terms : List (SourceCountTerm mA (stageWordWidth n cert.flats.length))}
    {sums : SplitCount mA (stageWordWidth n cert.flats.length)}
    (old : CertificateFlaggedLayer f loA mA pA arena ws u
      (stageWordWidth n cert.flats.length) (cert.flats.map (Affine.stagePlan n u))
      terms sums truth.val zero.val parent.val (fun i => (flagsA i).val)) :
    let w := stageWordWidth n cert.flats.length
    ∃ lo m p hi, ∃ tail : List Nat, ∃ xs : List (SourceCountTerm m w), ∃ ys : SplitCount m w,
      ∃ bottom : Fin p, ∃ bottomFlags : Fin 8 → Fin hi, ∃ g, ∃ e : Emission f g,
      arena ≤ hi ∧ Bounded hi g ∧ tail.length = ws.length+u ∧ (∀ i ∈ tail, i < hi) ∧
      CertificateFlaggedLayer g lo m p hi tail 0 w (cert.flats.map (Affine.stagePlan n 0))
        xs ys truth.val zero.val bottom.val (fun i => (bottomFlags i).val) ∧
      (bottom.val = parent.val ∨ [(bottom.val,false),(parent.val,true)] ∈ g) ∧
      hi ≤ arena+capAdaptiveGates cert.flats n w u ws.length ∧
      e.cost ≤ capAdaptiveSteps cert.flats n w u ws.length := by
  dsimp only
  let w := stageWordWidth n cert.flats.length
  cases u with
  | zero => exact ⟨loA,mA,pA,arena,ws,terms,sums,parent,flagsA,f,.nil,Nat.le_refl _,
      hf,by simp,small,old,Or.inl rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ u =>
    have d : ws.length+(u+2) = n := by omega
    obtain ⟨mB,pB,hiB,ts,cs,next,flagsB,g,first,bg,layer,edge,gc,tc⟩ :=
      emitAdaptiveBoundaryStep cert ws u d truth zero one z0 small hf parent flagsA old
    have leB : arena+1 ≤ hiB := by
      have a := layer.lowerCount
      have b := layer.lowerParent
      have c := layer.upperCap
      omega
    have tLe : arena ≤ hiB := by omega
    have safe : ∀ i ∈ arena::ws, i < hiB := by
      intro i hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have e := small i hm
        omega
    have nd : (arena::ws).length+(u+1) = n := by simp only [List.length_cons]; omega
    obtain ⟨loC,mC,pC,hiC,tail,xs,ys,bottom,last,f',rest,leC,bf,len,tailSmall,final,lastLink,bCost,cost⟩ :=
      emitAdaptiveBoundaryChain cert (arena::ws) u nd (wordUp tLe truth) (wordUp tLe zero)
        (first.keep _ one) (first.keep _ z0) safe bg next flagsB layer
    have align : ∃ h, ∃ t : Trace f' h, [(bottom.val,false),(parent.val,true)] ∈ h ∧ t.cost ≤ 4 := by
      rcases lastLink with e|p
      · exact ⟨f',.nil,by rw [e]; exact rest.keep _ edge,by simp [Trace.cost]⟩
      · exact orientedResolve next.val _ _ [(bottom.val,false)] [(parent.val,true)]
          _ p (rest.keep _ edge) (by simp [or_comm]) (by simp) (by simp)
    obtain ⟨g',r,done,sz⟩ := align
    obtain ⟨finalFormula,safeTrace,bound,sc,inc⟩ := r.keepArena bf
    have keep : ∀ c ∈ f', c ∈ finalFormula := fun c hc => inc _ (r.keep _ hc) (bf _ hc)
    have link : [(bottom.val,false),(parent.val,true)] ∈ finalFormula := by
      apply inc _ done
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl
      · exact Nat.lt_of_lt_of_le bottom.isLt final.upperCap
      · exact Nat.lt_of_lt_of_le parent.isLt (Nat.le_trans old.upperCap (Nat.le_trans tLe leC))
    let em := first.append (rest.append (.batch safeTrace .nil))
    have reached : tail.length = ws.length+(u+1) := by simp only [List.length_cons] at len; omega
    refine ⟨loC,mC,pC,hiC,tail,xs,ys,bottom,last,finalFormula,em,Nat.le_trans tLe leC,
      bound,reached,tailSmall,final.retain keep,Or.inr link,?_,?_⟩
    · simp only [capAdaptiveGates,List.length_cons]
      simp only [List.length_cons] at bCost
      let ss := cert.flats.map (Affine.stagePlan n u)
      change hiB ≤ arena+1+(ss.map (sourceTermGates (ws.length+1) w)).sum+71*w+ss.length*(121*w) at gc
      change hiC ≤ hiB+capAdaptiveGates cert.flats n w u (ws.length+1) at bCost
      change hiC ≤ arena+(1+(ss.map (sourceTermGates (ws.length+1) w)).sum+71*w+
        ss.length*(121*w)+capAdaptiveGates cert.flats n w u (ws.length+1))
      omega
    · let ss := cert.flats.map (Affine.stagePlan n u)
      let old := cert.flats.map (Affine.stagePlan n (u+1))
      simp only [em,Emission.costAppend,Emission.cost,Nat.add_zero,sc,capAdaptiveSteps,List.length_cons]
      simp only [List.length_cons] at cost
      change first.cost ≤ (ss.map (sourceTermCost (ws.length+1) w)).sum+21016+213392801*w+
        ss.length*(256+522234460*w)+2*capAdjacentCost old ws.length w at tc
      change rest.cost ≤ capAdaptiveSteps cert.flats n w u (ws.length+1) at cost
      change first.cost+(rest.cost+r.cost) ≤ (ss.map (sourceTermCost (ws.length+1) w)).sum+
        21016+213392801*w+ss.length*(256+522234460*w)+2*capAdjacentCost old ws.length w+
        capAdaptiveSteps cert.flats n w u (ws.length+1)+4
      omega
termination_by u
decreasing_by simp_wf; subst_vars; omega

end HittingXor.ER
