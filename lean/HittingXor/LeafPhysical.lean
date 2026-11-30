import HittingXor.RootBoundary
import HittingXor.LeafCover

namespace HittingXor.ER

private theorem posAdder.pinnedRow (ids : Nat → Nat) (a b : Bool)
    (p : posAdder.Realized f ids) (zero : [(ids 2,false)] ∈ f) (j : Nat) (low : 3 ≤ j) (high : j < 14) :
    let v : Valuation := fun i => if i = 0 then a else if i = 1 then b else false
    ∃ g, ∃ t : Trace f g,
      [(ids 0,!a),(ids 1,!b),(ids j, posAdder.evaluate v j)] ∈ g ∧ t.cost ≤ 94 := by
  dsimp only
  let v : Valuation := fun i => if i = 0 then a else if i = 1 then b else false
  let goal : Clause := [(ids 0,!a),(ids 1,!b),(ids j,posAdder.evaluate v j)]
  let seeds : GateEvaluations f goal [(ids 2,false)] :=
    .push .empty ⟨[],zero,by simp⟩ (Nat.zero_le _)
  have known (i : Nat) (hi : i < 3) : forcedOn goal [(ids 2,false)] (ids i,v i) := by
    have ord : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ord with rfl|rfl|rfl
    · exact Or.inl (by simp [goal,flip,v])
    · exact Or.inl (by simp [goal,flip,v])
    · exact Or.inr (by simp [v])
  obtain ⟨vs,ev,len,_,out,_⟩ := posAdder.propagateRealized ids v p seeds known
  obtain ⟨g,t,clause,tc⟩ := ev.close (out j low high) (by simp [goal])
  have len' : vs.length ≤ 12 := by simpa using (show vs.length + 3 ≤ 1 + 14 from len)
  exact ⟨g,t,clause,by omega⟩

private theorem posAdder.pinnedCarry (ids : Nat → Nat) (a b : Bool)
    (p : posAdder.Realized f ids) (zero : [(ids 2,false)] ∈ f)
    (allowed : (a && b) = false) :
    ∃ g, ∃ t : Trace f g, [(ids 0,!a),(ids 1,!b),(ids 13,false)] ∈ g ∧ t.cost ≤ 94 := by
  obtain ⟨g,t,row,tc⟩ := posAdder.pinnedRow ids a b p zero 13 (by decide) (by decide)
  let v : Valuation := fun i => if i = 0 then a else if i = 1 then b else false
  have bnd := congrArg Prod.snd (posAdderBits v)
  have ev : posAdder.evaluate v 13 = false := by
    cases a <;> cases b <;> simp_all [v,addBit]
  change [(ids 0,!a),(ids 1,!b),(ids 13,posAdder.evaluate v 13)] ∈ g at row
  exact ⟨g,t,ev ▸ row,tc⟩

/-- Existing least-significant adder column: obtain the OR cover clause
    and the false carry under the already-proved pair exclusion. -/
theorem replayLeafLowColumn (ids : Nat → Nat) (p : posAdder.Realized f ids)
    (zero : [(ids 2,false)] ∈ f) (exclude : [(ids 0,false),(ids 1,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 12,false),(ids 0,true),(ids 1,true)] ∈ g ∧
      [(ids 13,false)] ∈ g ∧ t.cost ≤ 500 := by
  obtain ⟨mid,s,low,sc⟩ := posAdder.pinnedRow ids false false p zero 12 (by decide) (by decide)
  have ls : [(ids 0,true),(ids 1,true),(ids 12,false)] ∈ mid := by
    exact low
  let cover : Clause := [(ids 12,false),(ids 0,true),(ids 1,true)]
  let reorient : Trace mid (cover::mid) := .weak ls (by simp [cover,or_assoc,or_comm,or_left_comm]) .nil
  let pre := s.thenDo reorient
  let row (a b : Bool) : Clause := [(ids 0,!a),(ids 1,!b),(ids 13,false)]
  let cut := [row false false,row false true,row true false,row true true]
  have proof (a b : Bool) : ∃ g, ∃ t : Trace (cover::mid) g, row a b ∈ g ∧ t.cost ≤ 94 := by
    by_cases h : (a && b) = false
    · exact posAdder.pinnedCarry ids a b (p.mono pre.keep) (pre.keep _ zero) h
    · have ht : a = true ∧ b = true := by cases a <;> cases b <;> simp_all
      obtain ⟨rfl,rfl⟩ := ht
      exact ⟨_,.weak (pre.keep _ exclude) (by simp [row]) .nil,
        List.mem_cons_self ..,by change 1 ≤ 94; decide⟩
  obtain ⟨g,t,all,tc⟩ := deriveBatch (cover::mid) cut 94 (by
    intro c hc
    simp only [cut,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact proof false false
    · exact proof false true
    · exact proof true false
    · exact proof true true)
  obtain ⟨g1,r,fwd,rc⟩ := orientedResolve (ids 1) _ _
    [(ids 0,true),(ids 13,false)] [(ids 0,true),(ids 13,false)] [(ids 0,true),(ids 13,false)]
    (all (row false false) (by simp [cut])) (all (row false true) (by simp [cut]))
    (by simp [row,or_comm,or_left_comm,or_assoc]) (by simp [row,or_comm,or_left_comm,or_assoc]) (by simp)
  obtain ⟨g2,u,rev,uc⟩ := orientedResolve (ids 1) _ _
    [(ids 0,false),(ids 13,false)] [(ids 0,false),(ids 13,false)] [(ids 0,false),(ids 13,false)]
    (r.keep _ (all (row true false) (by simp [cut]))) (r.keep _ (all (row true true) (by simp [cut])))
    (by simp [row,or_comm,or_left_comm,or_assoc]) (by simp [row,or_comm,or_left_comm,or_assoc]) (by simp)
  obtain ⟨g3,v,clear,vc⟩ := orientedResolve (ids 0) _ _ [(ids 13,false)] [(ids 13,false)] [(ids 13,false)]
    (u.keep _ fwd) rev (by simp) (by simp) (by simp)
  let after := t.thenDo (r.thenDo (u.thenDo v))
  refine ⟨g3,pre.thenDo after,after.keep _ (List.mem_cons_self ..),clear,?_⟩
  simp only [pre,after,Trace.costThen]
  have fixedCost : reorient.cost = 1 := rfl
  rw [fixedCost]
  simp only [cut,List.length_cons,List.length_nil] at tc
  omega


theorem RealizedRipple.replayZeroTail (p : RealizedRipple f cin xs outs cout)
    (both : ∀ x ∈ xs, [(x.1,false)] ∈ f ∧ [(x.2,false)] ∈ f)
    (seed : [(cin,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, (∀ x ∈ outs, [(x,false)] ∈ g) ∧ [(cout,false)] ∈ g ∧ t.cost ≤ 112*xs.length := by
  cases p with
  | nil => exact ⟨f,.nil,by simp,seed,by simp [Trace.cost]⟩
  | cons ids real eqA eqB eqC tail =>
    obtain ⟨a,b⟩ := both _ (List.mem_cons_self ..)
    obtain ⟨mid,tr,sum,carry,tc⟩ := posAdder.replayColumnUnits ids false false false real
      (eqA.symm ▸ a) (eqB.symm ▸ b) (eqC.symm ▸ seed)
    have pass : [(ids 13,false)] ∈ mid := carry
    have sh : [(ids 12,false)] ∈ mid := sum
    -- Apply a recursive replay on the stronger clause arena; the new carry
    -- was actually derived above and is not a premise of the old arena.
    obtain ⟨g,r,units,last,rc⟩ := RealizedRipple.replayZeroTail (tail.mono tr.keep)
      (fun x hx => let h := both x (List.mem_cons_of_mem _ hx); ⟨tr.keep _ h.1,tr.keep _ h.2⟩) pass
    refine ⟨g,tr.thenDo r,?_,last,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact r.keep _ sh
      · exact units _ hx
    · rw [Trace.costThen,List.length_cons,Nat.mul_succ]
      omega
termination_by xs.length
decreasing_by simp_wf; subst_vars; first | omega | simp

theorem replayLeafAdder (p : RealizedRipple f zero ((prev::a).zip (hit::b)) out last)
    (zz : [(zero,false)] ∈ f) (pair : [(prev,false),(hit,false)] ∈ f)
    (highA : ∀ x ∈ a, [(x,false)] ∈ f) (highB : ∀ x ∈ b, [(x,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, ∃ low highs,
      out = low::highs ∧ [(low,false),(prev,true),(hit,true)] ∈ g ∧
      (∀ j ∈ highs, [(j,false)] ∈ g) ∧ [(last,false)] ∈ g ∧
      t.cost ≤ 500+112*(a.zip b).length := by
  rw [List.zip_cons_cons] at p
  cases p with
  | cons ids real eqA eqB eqC tail =>
    have ex : [(ids 0,false),(ids 1,false)] ∈ f := by simpa only [eqA,eqB] using pair
    obtain ⟨mid,t,low,clear,tc⟩ := replayLeafLowColumn ids real (eqC.symm ▸ zz) ex
    obtain ⟨g,u,highs,last,nc⟩ := (tail.mono t.keep).replayZeroTail (by
      intro j hj
      obtain ⟨x,y⟩ := List.of_mem_zip hj
      exact ⟨t.keep _ (highA _ x),t.keep _ (highB _ y)⟩) clear
    exact ⟨g,t.thenDo u,ids 12,_,rfl,by simpa only [eqA,eqB] using u.keep _ low,highs,last,
      by rw [Trace.costThen]; omega⟩


def LeafTerm (f : Cnf) (word : List Nat) (hit : Nat) : Prop :=
  ∃ high, word = hit::high ∧ ∀ j ∈ high, [(j,false)] ∈ f

private theorem LeafTerm.keep (p : LeafTerm f w hit) (keep : ∀ c ∈ f, c ∈ g) :
    LeafTerm g w hit := by
  obtain ⟨high,e,zero⟩ := p
  exact ⟨high,e,fun j h => keep _ (zero j h)⟩

private theorem leafAlignedLengths (p : AlignedWires P as bs) : as.length = bs.length := by
  induction p <;> simp_all

set_option maxRecDepth 8192 in
/-- Actual leaf fold: carry a low-bit cover and exclusions against future
    hits, replay the already-allocated low and high ripple columns, and
    retain a false unit on every upper bit of the actual final word. -/
theorem replayLeafFoldFrom
    (fold : CountRippleFold f lo hi z terms (start::above) final)
    (data : AlignedWires (LeafTerm f) terms hits)
    (widths : ∀ ws ∈ terms, ws.length ≤ w+1)
    (z0 : [(z,false)] ∈ f)
    (zeros : ∀ i ∈ above, [(i,false)] ∈ f)
    (used : Clause) (cover : (start,false)::used ∈ f)
    (future : ∀ j ∈ hits, [(start,false),(j,false)] ∈ f)
    (apart : hits.Pairwise (fun a b => [(a,false),(b,false)] ∈ f)) :
    ∃ g, ∃ t : Trace f g, ∃ low high, final = low::high ∧
      (low,false)::((hits.reverse.map (·,true))++used) ∈ g ∧
      (∀ j ∈ high, [(j,false)] ∈ g) ∧
      t.cost ≤ (503+112*w)*terms.length+6*terms.length*terms.length := by
  cases data with
  | nil =>
    cases fold
    exact ⟨f,.nil,start,above,rfl,by simpa using cover,zeros,by simp [Trace.cost]⟩
  | @cons term hit terms hits head tail =>
    obtain ⟨rest,rfl,zTerm⟩ := head
    cases fold with
    | cons adder later =>
      obtain ⟨mid,p,next,upper,isOut,result,zeroed,_,pc⟩ := replayLeafAdder adder.realized
        z0 (future _ (List.mem_cons_self ..)) zeros zTerm
      subst isOut
      obtain ⟨mid',q,cov,qc⟩ := coverStep start hit next used result (p.keep _ cover)
      let first := p.thenDo q
      let fs := hits.map fun j => [(next,false),(j,false)]
      obtain ⟨m,t,ex,tc⟩ := deriveBatch mid' fs 6 (by
        intro cl hcl
        obtain ⟨h,hm,rfl⟩ := List.mem_map.mp hcl
        exact excludeStep start hit next h (q.keep _ result)
          (first.keep _ (future _ (List.mem_cons_of_mem _ hm)))
          (first.keep _ ((List.pairwise_cons.mp apart).1 _ hm)))
      let init := first.thenDo t
      obtain ⟨g,u,a,b,out,cv,zs,uc⟩ := replayLeafFoldFrom (later.mono init.keep)
        (tail.mono (fun _ _ h => h.keep init.keep))
        (fun word h => widths word (List.mem_cons_of_mem _ h)) (init.keep _ z0)
        (fun j hj => (q.thenDo t).keep _ (zeroed j hj))
        ((hit,true)::used) (t.keep _ cov)
        (fun j hj => ex _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
        ((List.pairwise_cons.mp apart).2.imp (fun h => init.keep _ h))
      refine ⟨g,init.thenDo u,a,b,out,?_,zs,?_⟩
      · simpa [List.reverse_cons,List.map_append,List.append_assoc] using cv
      · have termSize := widths _ (List.mem_cons_self ..)
        have few : (above.zip rest).length ≤ w := by
          rw [List.length_zip]
          simp only [List.length_cons] at termSize
          have h := Nat.min_le_right above.length rest.length
          omega
        have cLen : hits.length = terms.length := (leafAlignedLengths tail).symm
        simp only [fs,List.length_map] at tc
        rw [cLen] at tc
        let k := 503+112*w
        have mono : 6*terms.length*(terms.length+1) ≤ 6*(terms.length+1)*(terms.length+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
        rw [Nat.mul_succ (6*terms.length)] at mono
        simp only [init,first,Trace.costThen,List.length_cons]
        change p.cost+q.cost+t.cost+u.cost ≤
          k*(terms.length+1)+6*(terms.length+1)*(terms.length+1)
        rw [Nat.mul_succ k]
        change u.cost ≤ k*terms.length+6*terms.length*terms.length at uc
        have steps : p.cost+q.cost ≤ k := by dsimp [k]; omega
        omega
termination_by terms.length
decreasing_by simp_wf; subst_vars; simp


theorem replayLeafFold
    (fold : CountRippleFold f lo hi z terms (List.replicate (w+1) z) final)
    (data : AlignedWires (LeafTerm f) terms hits)
    (widths : ∀ ws ∈ terms, ws.length ≤ w+1)
    (z0 : [(z,false)] ∈ f)
    (apart : hits.Pairwise (fun a b => [(a,false),(b,false)] ∈ f)) :
    ∃ g, ∃ t : Trace f g, ∃ low high, final = low::high ∧
      (low,false)::hits.reverse.map (·,true) ∈ g ∧
      (∀ j ∈ high, [(j,false)] ∈ g) ∧
      t.cost ≤ (504+112*w)*terms.length+6*terms.length*terms.length := by
  obtain ⟨mid,t,excl,tc⟩ := liftExcluded z hits z0
  have carry := t.keep _ z0
  have grow := fold.mono t.keep
  rw [List.replicate_succ] at grow
  obtain ⟨g,u,low,high,same,covers,zeros,uc⟩ := replayLeafFoldFrom grow
    (data.mono (fun _ _ h => h.keep t.keep)) widths carry
    (fun j hj => by rw [(List.mem_replicate.mp hj).2]; exact carry) [] carry excl
    (apart.imp (fun h => t.keep _ h))
  refine ⟨g,t.thenDo u,low,high,same,by simpa using covers,zeros,?_⟩
  have equal := leafAlignedLengths data
  rw [← equal] at tc
  rw [Trace.costThen,show 504+112*w = 503+112*w+1 by omega,Nat.add_mul,Nat.one_mul]
  omega

end HittingXor.ER
