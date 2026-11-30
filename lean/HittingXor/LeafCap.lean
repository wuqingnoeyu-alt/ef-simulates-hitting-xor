import HittingXor.CapBoundary
import HittingXor.LeafPhysical

namespace HittingXor.ER

private theorem capLane.evalPin (s : Bool) (a b prior : Bool) :
    (capLane s).evaluate (fun j =>
      if j = 0 then s == a else if j = 1 then s == b else prior) 9 =
      Word.leColumn a b prior := by
  rw [capLaneBit]
  cases s <;> cases a <;> cases b <;> simp [signedValue]

private theorem capLane.unitAtTop (ids : Nat → Nat) (s : Bool)
    (p : (capLane s).Realized f ids)
    (right : [(ids 1,s)] ∈ f) (prior : [(ids 2,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 9,true)] ∈ g ∧ t.cost ≤ 150 := by
  have row (a : Bool) : ∃ g, ∃ t : Trace f g, [(ids 0,!(s == a)),(ids 9,true)] ∈ g ∧
      t.cost ≤ 73 := by
    let goal : Clause := [(ids 0,!(s == a)),(ids 9,true)]
    let known : Clause := [(ids 1,s),(ids 2,true)]
    let seeds : GateEvaluations f goal known :=
      .push (.push .empty ⟨[],prior,by simp⟩ (by simp)) ⟨[],right,by simp⟩ (by simp)
    let v : Valuation := fun j => if j = 0 then s == a else if j = 1 then s else true
    have force (j : Nat) (hj : j < 3) : forcedOn goal known (ids j,v j) := by
      have j' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases j' with rfl|rfl|rfl
      · exact Or.inl (by simp [goal,flip,v])
      · exact Or.inr (by simp [known,v])
      · exact Or.inr (by simp [known,v])
    obtain ⟨us,proof,len,_,out,_⟩ := (capLane s).propagateRealized ids v p seeds force
    have x : (capLane s).evaluate v 9 = true := by
      have ee := capLane.evalPin s a true true
      simpa [v,Word.leColumn] using ee
    obtain ⟨g,t,mem,tc⟩ := proof.close (x ▸ out 9 (by decide) (by decide)) (by simp [goal])
    have grew : us.length ≤ 9 := by simpa using (show us.length+3 ≤ 2+10 from len)
    exact ⟨g,t,mem,by omega⟩
  obtain ⟨m,t,a,tc⟩ := row s
  obtain ⟨g,r,b,rc⟩ := row (!s)
  obtain ⟨g',q,keep,qc⟩ := r.rebase m t.keep
  have as' : [(ids 0,false),(ids 9,true)] ∈ g' := by
    have e := q.keep _ a
    cases s <;> simpa using e
  have bs' : [(ids 0,true),(ids 9,true)] ∈ g' := by
    have e := keep _ b
    cases s <;> simpa using e
  obtain ⟨out,u,yes,uc⟩ := orientedResolve (ids 0) _ _ [(ids 9,true)] [(ids 9,true)] [(ids 9,true)]
    bs' as' (by simp) (by simp) (by simp)
  exact ⟨out,t.thenDo (q.thenDo u),yes,by simp only [Trace.costThen,qc]; omega⟩

private theorem capLane.unitOnZero (ids : Nat → Nat) (s : Bool)
    (p : (capLane s).Realized f ids)
    (left : [(ids 0,!s)] ∈ f) (right : [(ids 1,!s)] ∈ f) (prior : [(ids 2,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 9,true)] ∈ g ∧ t.cost ≤ 80 := by
  let us : Clause := [(ids 0,!s),(ids 1,!s),(ids 2,true)]
  let seeds : GateEvaluations f [] us := unitsAsGateEvaluations us (by
    intro x hx
    simp only [us,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact left
    · exact right
    · exact prior)
  let v : Valuation := fun j => if j = 0 then !s else if j = 1 then !s else true
  have force (j : Nat) (hj : j < 3) : forcedOn [] us (ids j,v j) := by
    have j' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases j' with rfl|rfl|rfl <;> exact Or.inr (by simp [v,us])
  obtain ⟨known,proof,len,_,out,_⟩ := (capLane s).propagateRealized ids v p seeds force
  obtain ⟨g,t,units,tc⟩ := proof.trail.replayUnits
  have v9 : (capLane s).evaluate v 9 = true := by
    have ee := capLane.evalPin s false false true
    simpa [v,Word.leColumn] using ee
  have e : known.length ≤ 10 := by simpa using (show known.length+3 ≤ 3+10 from len)
  have bnd := proof.linearBudget
  exact ⟨g,t,units _ (v9 ▸ out 9 (by decide) (by decide)),by omega⟩

theorem CapRipple.replayZeroCap (p : CapRipple f lo hi seed xs out)
    (zeros : ∀ x ∈ xs, [x.1.phase false] ∈ f ∧ [x.2.phase false] ∈ f)
    (start : [(seed,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(out,true)] ∈ g ∧ t.cost ≤ 80*xs.length := by
  cases p with
  | nil => exact ⟨f,.nil,start,by simp [Trace.cost]⟩
  | cons ids s gate range rest =>
    obtain ⟨a,b⟩ := zeros _ (List.mem_cons_self ..)
    obtain ⟨mid,t,new,tc⟩ := capLane.unitOnZero ids s gate (by simpa [Lit.phase] using a)
      (by simpa [Lit.phase] using b) start
    obtain ⟨g,u,yes,uc⟩ := CapRipple.replayZeroCap
      (rest.retain t.keep (Nat.le_refl _) (Nat.le_refl _))
      (fun x h => let q := zeros x (List.mem_cons_of_mem _ h); ⟨t.keep _ q.1,t.keep _ q.2⟩) new
    exact ⟨g,t.thenDo u,yes,by rw [Trace.costThen,List.length_cons,Nat.mul_succ]; omega⟩
termination_by xs.length
decreasing_by simp_wf; subst_vars; simp

/-- If every upper count bit is clear, the existing comparison with one
    is true whatever value the actual low count bit takes. -/
theorem CapRipple.replayLeafBelow (p : CapRipple f lo hi seed (bottom::rest) out)
    (capOne : [bottom.2.phase true] ∈ f)
    (zeros : ∀ x ∈ rest, [x.1.phase false] ∈ f ∧ [x.2.phase false] ∈ f)
    (start : [(seed,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(out,true)] ∈ g ∧ t.cost ≤ 150+80*rest.length := by
  cases p with
  | cons ids s gate range next =>
    obtain ⟨mid,t,new,tc⟩ := capLane.unitAtTop ids s gate (by simpa [Lit.phase] using capOne) start
    obtain ⟨g,u,yes,uc⟩ := (next.retain t.keep (Nat.le_refl _) (Nat.le_refl _)).replayZeroCap
      (fun x h => let q := zeros x h; ⟨t.keep _ q.1,t.keep _ q.2⟩) new
    exact ⟨g,t.thenDo u,yes,by rw [Trace.costThen]; omega⟩

end HittingXor.ER
