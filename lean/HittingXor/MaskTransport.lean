import HittingXor.WordCongruence
import HittingXor.SelectedConflict
import HittingXor.SharedParity
import HittingXor.PrefixCountGates

namespace HittingXor.ER

private theorem transferHitRow (conds : Clause) (h a b : Nat)
    (start : [(h,false),(a,false)] ∈ f)
    (eq : GuardedWireEq f conds a b) :
    ∃ g, ∃ t : Trace f g, (b,false)::(h,false)::conds ∈ g ∧ t.cost ≤ 4 := by
  let target : Clause := (b,false)::(h,false)::conds
  rcases eq with rfl|same
  · exact ⟨target::f,.weak start (by simp [target]) .nil,by simp [target],by simp [Trace.cost]⟩
  · have eqClause := same false
    let A : Clause := [(a,false),(h,false)]
    let B : Clause := (a,true)::(b,false)::conds
    let M : Clause := resolvent false [(h,false)] ((b,false)::conds)
    let out := target::M::B::A::f
    let pr : Trace f out :=
      .weak (b := A) start (by simp [A,or_comm]) <|
      .weak (b := B) (List.mem_cons_of_mem _ eqClause) (by simp [B,or_assoc,or_left_comm,or_comm]) <|
      .res (s := false) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) <|
      .weak (b := target) (List.mem_cons_self ..) (by simp [M,resolvent,target,or_assoc,or_left_comm,or_comm]) .nil
    exact ⟨out,pr,by simp [out,target],Nat.le_refl _⟩

private theorem alignedMember {R : α → β → Prop} (rows : AlignedWires R xs ys) (y : β)
    (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction rows with
  | nil => simp at hy
  | @cons x y' xs ys agree rest ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,List.mem_cons_self ..,agree⟩
    · obtain ⟨j,hj,p⟩ := ih hy
      exact ⟨j,List.mem_cons_of_mem _ hj,p⟩

/-- Transport a hit through the two real row conjunctions, using the
    projected zero clauses for each source row and actual destination gates. -/
theorem guardedHitForward (conds : Clause) (root a b : Nat)
    (one : [(root,true)] ∈ f)
    (dst : RowAndDefined f root ys b)
    (src : ∀ x ∈ xs, [(a,false),(x,false)] ∈ f)
    (rows : AlignedWires (GuardedWireEq f conds) xs ys) :
    ∃ g, ∃ t : Trace f g, conds ++ [(a,false),(b,true)] ∈ g ∧
      t.cost ≤ 2+ys.length*(6*conds.length+22) := by
  let goalRows := ys.map fun y => (y,false)::(a,false)::conds
  obtain ⟨mid,t,zeros,tc⟩ := deriveBatch f goalRows 4 (by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    obtain ⟨x,hx,h⟩ := alignedMember rows y hy
    exact transferHitRow conds a x y (src x hx) h)
  obtain ⟨g,u,derived,uc⟩ :=
    (dst.mono t.keep).derive ((a,false)::conds) (t.keep _ one) (by
      intro y hy
      exact zeros _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
  let target := conds ++ [(a,false),(b,true)]
  let finish : Trace g (target::g) := .weak (b := target) derived
    (by simp [target,or_assoc,or_left_comm,or_comm]) .nil
  refine ⟨_,t.thenDo (u.thenDo finish),by simp [target],?_⟩
  have cost : finish.cost = 1 := rfl
  simp only [Trace.costThen,cost]
  simp only [goalRows,List.length_map] at tc
  rw [show 6*((a,false)::conds).length+12 = 6*conds.length+6+12 by
    simp only [List.length_cons]; omega] at uc
  have h : ys.length * (6*conds.length+22) =
      ys.length*(6*conds.length+6+12)+ys.length*4 := by rw [← Nat.mul_add]
  rw [h]
  omega

theorem AlignedWires.guardedSymm (h : AlignedWires (GuardedWireEq f conds) xs ys) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g conds) ys xs ∧ t.cost ≤ 2*xs.length := by
  induction h with
  | nil => exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons x y xs ys one more ih =>
    obtain ⟨mid,t,row,tc⟩ := guardedEqSymm conds x y one
    obtain ⟨_,u,rest,uc⟩ := ih
    obtain ⟨g,v,keep,vc⟩ := u.rebase mid t.keep
    refine ⟨g,t.thenDo v,.cons (row.keep v) (rest.mono fun _ _ h =>
      h.elim Or.inl (fun p => Or.inr fun bit => keep _ (p bit))),?_⟩
    rw [Trace.costThen,vc]
    simp only [List.length_cons,Nat.mul_succ]
    omega

/-- Once the corresponding deficit rows are aligned, both directions
    of the hit equality follow on the *existing* conjunction outputs. -/
theorem guardedHitCongruenceTwoPins (conds : Clause) (lroot rroot a b : Nat)
    (leftOne : [(lroot,true)] ∈ f) (rightOne : [(rroot,true)] ∈ f)
    (left : RowAndDefined f lroot xs a)
    (right : RowAndDefined f rroot ys b)
    (lproj : ∀ x ∈ xs, [(a,false),(x,false)] ∈ f)
    (rproj : ∀ y ∈ ys, [(b,false),(y,false)] ∈ f)
    (rows : AlignedWires (GuardedWireEq f conds) xs ys) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds a b ∧
      t.cost ≤ 5+ys.length*(6*conds.length+22)+xs.length*(6*conds.length+24) := by
  obtain ⟨mid,t,forward,tc⟩ := guardedHitForward conds rroot a b rightOne right lproj rows
  obtain ⟨mid',u,swapped,uc⟩ := (rows.mono (fun _ _ h => h.keep t)).guardedSymm
  let front := t.thenDo u
  obtain ⟨out,v,backward,vc⟩ := guardedHitForward conds lroot b a (front.keep _ leftOne)
    (left.mono front.keep) (fun y hy => front.keep _ (rproj y hy)) swapped
  let target := conds ++ [(a,true),(b,false)]
  let finish : Trace out (target::out) := .weak (b := target) backward
    (by simp [target,or_assoc,or_left_comm,or_comm]) .nil
  refine ⟨_,front.thenDo (v.thenDo finish),Or.inr ?_,?_⟩
  · intro bit
    cases bit with
    | false => exact List.mem_cons_self ..
    | true => exact finish.keep _ (v.keep _ (u.keep _ forward))
  · have cost : finish.cost = 1 := rfl
    simp only [front,Trace.costThen,cost]
    rw [show xs.length*(6*conds.length+24) = xs.length*(6*conds.length+22)+xs.length*2 by
      rw [← Nat.mul_add]]
    omega

theorem guardedHitCongruence (conds : Clause) (root a b : Nat)
    (one : [(root,true)] ∈ f)
    (left : RowAndDefined f root xs a)
    (right : RowAndDefined f root ys b)
    (lproj : ∀ x ∈ xs, [(a,false),(x,false)] ∈ f)
    (rproj : ∀ y ∈ ys, [(b,false),(y,false)] ∈ f)
    (rows : AlignedWires (GuardedWireEq f conds) xs ys) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds a b ∧
      t.cost ≤ 5+ys.length*(6*conds.length+22)+xs.length*(6*conds.length+24) :=
  guardedHitCongruenceTwoPins conds root root a b one one left right lproj rproj rows

/-- Use a template's already-present extension axioms to propagate a
    fully assigned input through the mapped circuit. IDs need not match
    template positions. Aliased inputs remain sound because each
    propagation cites its actual gate clause. -/
theorem Circuit.propagateRealized (p : Circuit n k) (ids : Nat → Nat) (v : Valuation)
    (real : p.Realized f ids) (g : GateEvaluations f c us)
    (forced : ∀ j, j < n → forcedOn c us (ids j,v j)) :
    ∃ vs, ∃ _ : GateEvaluations f c vs,
      vs.length + n ≤ us.length + k ∧
      (∀ j, j < k → forcedOn c vs (ids j,p.evaluate v j)) ∧
      (∀ j, n ≤ j → j < k → (ids j,p.evaluate v j) ∈ vs) ∧
      (∀ l ∈ us, l ∈ vs) := by
  induction p generalizing v us with
  | stop => exact ⟨us,g,by omega,forced,fun j h h' => (Nat.not_lt_of_ge h h').elim,fun _ h => h⟩
  | @gate n k a b ha hb rest ih =>
    let al : Lit := (ids a.1,a.2)
    let bl : Lit := (ids b.1,b.2)
    let nv := evaluateAnd v n a b
    let u : Lit := (ids n,nv n)
    have holds {l : Lit} (p : forcedOn c us (ids l.1,v l.1))
        (h : signedValue v l = true) : forcedOn c us (ids l.1,l.2) := by
      obtain ⟨i,s⟩ := l
      cases e : v i <;> cases s <;> simp_all [signedValue]
    have fails {l : Lit} (p : forcedOn c us (ids l.1,v l.1))
        (h : signedValue v l = false) : forcedOn c us (flip (ids l.1,l.2)) := by
      obtain ⟨i,s⟩ := l
      cases e : v i <;> cases s <;> simp_all [signedValue,flip]
    have reason : ∃ r : Reason f c us [u], r.blockers.length ≤ 2 := by
      cases ea : signedValue v a <;> cases eb : signedValue v b
      · have eq : u = (ids n,false) := by simp [u,nv,evaluateAnd,ea]
        rw [eq]
        exact ⟨andFalse (ids n) al (real.1 _ (by simp [ext,al,bl]))
          (fails (forced _ ha) ea),by simp [andTrue,andFalse]⟩
      · have eq : u = (ids n,false) := by simp [u,nv,evaluateAnd,ea]
        rw [eq]
        exact ⟨andFalse (ids n) al (real.1 _ (by simp [ext,al,bl]))
          (fails (forced _ ha) ea),by simp [andTrue,andFalse]⟩
      · have eq : u = (ids n,false) := by simp [u,nv,evaluateAnd,eb]
        rw [eq]
        exact ⟨andFalse (ids n) bl (real.1 _ (by simp [ext,al,bl]))
          (fails (forced _ hb) eb),by simp [andTrue,andFalse]⟩
      · have eq : u = (ids n,true) := by simp [u,nv,evaluateAnd,ea,eb]
        rw [eq]
        exact ⟨andTrue (ids n) al bl (real.1 _ (by simp [ext,al,bl]))
          (holds (forced _ ha) ea) (holds (forced _ hb) eb),by simp [andTrue,andFalse]⟩
    obtain ⟨r,rc⟩ := reason
    let next := GateEvaluations.push g r rc
    have h (j : Nat) (hj : j < n+1) : forcedOn c (u::us) (ids j,nv j) := by
      by_cases same : j = n
      · subst j
        exact Or.inr (List.mem_cons_self ..)
      · have old := (forced j (by omega)).mono (vs := u::us) (fun _ q => List.mem_cons_of_mem u q)
        simpa [nv,evaluateAnd,same] using old
    obtain ⟨vs,out,cost,all,new,keep⟩ := ih nv real.2 next h
    refine ⟨vs,out,?_,all,?_,fun l hl => keep _ (List.mem_cons_of_mem _ hl)⟩
    · simp only [List.length_cons] at cost
      omega
    · intro j under over
      by_cases same : j = n
      · subst j
        change (ids n,rest.evaluate nv n) ∈ vs
        rw [rest.evaluateBelow nv (by omega)]
        exact keep _ (List.mem_cons_self ..)
      · exact new j (by omega) over

/-- The first physical coordinate with a chosen input bit produces
    exactly the restricted equation's RHS. -/
theorem ParityLaneFrame.pinFirst {lo hi seed input out : Nat} {coefficient : Bool}
    (p : ParityLaneFrame f lo hi seed input coefficient out) (rhs choice : Bool)
    (seedUnit : [(seed,rhs)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      [(input,!choice),(out,xor rhs (coefficient && choice))] ∈ g ∧ t.cost ≤ 52 := by
  let goal := [(input,!choice),(out,xor rhs (coefficient && choice))]
  obtain ⟨ids,real,keySeed,keyInput,keyOut,_⟩ := p.realize
  let v : Valuation := fun i => if i = 0 then rhs else choice
  let known : GateEvaluations f goal [(seed,rhs)] :=
    .push .empty ⟨[],seedUnit,by simp⟩ (Nat.zero_le _)
  have forced (i : Nat) (hi : i < 2) : forcedOn goal [(seed,rhs)] (ids i,v i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact Or.inr (by simp [keySeed,v])
    · exact Or.inl (by simp [keyInput,goal,flip,v])
  obtain ⟨us,prop,size,_,new,_⟩ := (parityLane coefficient).propagateRealized ids v real known forced
  have eval : (parityLane coefficient).evaluate v 6 = xor rhs (coefficient && choice) := by
    rw [parityLaneBits]
    rfl
  have lit := new 6 (by decide) (by decide)
  rw [keyOut,eval] at lit
  obtain ⟨g,t,member,cost⟩ := prop.close lit (by simp [goal])
  simp only [List.length_singleton] at size
  exact ⟨g,t,member,by omega⟩

/-- Equality with the restricted RHS pin derived from the actual first
    gate output, with no added gate or tautological input hypothesis. -/
theorem ParityLaneFrame.restrictSeed
    (p : ParityLaneFrame f lo hi seed input coeff out) (rhs choice : Bool) (target : Nat)
    (orig : [(seed,rhs)] ∈ f)
    (bit : [(target,xor rhs (coeff && choice))] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      GuardedWireEq g [(input,!choice)] target out ∧ t.cost ≤ 54 := by
  obtain ⟨mid,t,unit,tc⟩ := p.pinFirst rhs choice orig
  let v := xor rhs (coeff && choice)
  let A : Clause := [(input,!choice),(target,!v),(out,v)]
  let B : Clause := [(input,!choice),(target,v),(out,!v)]
  let u : Trace mid (B::A::mid) :=
    .weak (b := A) unit (by simp [A,v]) <|
    .weak (b := B) (List.mem_cons_of_mem _ (t.keep _ bit)) (by simp [B,v]) .nil
  refine ⟨_,t.thenDo u,Or.inr ?_,?_⟩
  · intro keepBit
    cases hv : v <;> cases keepBit <;> simp [A,B,hv]
  · rw [Trace.costThen]
    change t.cost+2 ≤ _
    omega

def parityGuardCost (c : Clause) : Nat := (2*((3*(c.length+3)+3)*16)+1)*5

theorem ParityLaneFrame.guardedCongruence
    (p : ParityLaneFrame f loL hiL a j mask outL)
    (q : ParityLaneFrame f loR hiR b j mask outR)
    (conds : Clause) (v : Valuation) (fixed : ∀ c ∈ conds, v c.1 = !c.2)
    (safeL : ∀ c ∈ conds, c.1 < loL ∨ hiL ≤ c.1)
    (safeR : ∀ c ∈ conds, c.1 < loR ∨ hiR ≤ c.1)
    (seed : GuardedWireEq f conds a b) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds outL outR ∧
      t.cost ≤ parityGuardCost conds := by
  obtain ⟨li,lf,l0,l1,l6,lr⟩ := p.realize
  obtain ⟨ri,rf,r0,r1,r6,rr⟩ := q.realize
  have noalias {lo hi id : Nat} (rng : lo ≤ id ∧ id < hi) (d : Nat)
      (safe : d < lo ∨ hi ≤ d) : d ≠ id := by
    rcases safe with h|h <;> omega
  have fresh (i : Nat) (lo : 2 ≤ i) (hi : i < 7) (d : Lit) (hd : d ∈ conds) :
      d.1 ≠ li i ∧ d.1 ≠ ri i :=
    ⟨noalias (lr i lo hi) d.1 (safeL d hd),noalias (rr i lo hi) d.1 (safeR d hd)⟩
  have inputs (i : Nat) (small : i < 2) : GuardedWireEq f conds (li i) (ri i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simpa [l0,r0] using seed
    · exact Or.inl (l1.trans r1.symm)
  obtain ⟨mid,t,eq,tc⟩ := (parityLane mask).existingCongruence li ri conds lf rf
    fresh v fixed inputs
  have next := eq 6 (by decide)
  rw [l6,r6] at next
  exact ⟨mid,t,next,tc⟩

/-- Align the actual parity scans on their common coordinate suffix. -/
theorem ParityLaneScan.guardedCongruence
    (left : ParityLaneScan f loL hiL a xs outL)
    (right : ParityLaneScan f loR hiR b xs outR)
    (conds : Clause) (v : Valuation) (fixed : ∀ c ∈ conds, v c.1 = !c.2)
    (safeL : ∀ c ∈ conds, c.1 < loL ∨ hiL ≤ c.1)
    (safeR : ∀ c ∈ conds, c.1 < loR ∨ hiR ≤ c.1)
    (seed : GuardedWireEq f conds a b) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds outL outR ∧
      t.cost ≤ parityGuardCost conds*xs.length := by
  cases left with
  | nil =>
    cases right
    exact ⟨f,.nil,seed,by simp [Trace.cost]⟩
  | cons p restL =>
    cases right with
    | cons q restR =>
      obtain ⟨mid,t,next,tc⟩ := p.guardedCongruence q conds v fixed safeL safeR seed
      obtain ⟨g,u,last,uc⟩ := ParityLaneScan.guardedCongruence
        (restL.transport t.keep (Nat.le_refl _) (Nat.le_refl _))
        (restR.transport t.keep (Nat.le_refl _) (Nat.le_refl _)) conds v fixed safeL safeR next
      refine ⟨g,t.thenDo u,last,?_⟩
      rw [Trace.costThen,List.length_cons,Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add tc uc) (Nat.le_of_eq (Nat.add_comm _ _))
termination_by xs.length
decreasing_by simp_wf; simp_all

/-- The old restricted row and the next full row have the same
    original suffix wires; the only unequal seed is discharged by the
    first gate's checked branch implication. -/
theorem restrictParityRow (ws : List Nat) (input : Nat) (choice : Bool)
    (e : Affine.Equation) (truth zeroId : Nat)
    (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f)
    (safeL : input < loL ∨ hiL ≤ input) (safeR : input < loR ∨ hiR ≤ input)
    (left : ParityLaneScan f loL hiL (rowSeed truth zeroId (Affine.restrict e choice))
      (rowCoordinates ws (Affine.restrict e choice)) outL)
    (right : ParityLaneScan f loR hiR (rowSeed truth zeroId e) (rowCoordinates (input::ws) e) outR) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g [(input,!choice)] outL outR ∧
      t.cost ≤ 54+parityGuardCost [(0,false)]*ws.length := by
  rw [rowCoordinatesCons ws input e choice] at right
  cases right with
  | cons first suffix =>
    have h : (Affine.restrict e choice).rhs = xor e.rhs (Affine.head e && choice) := by
      change Affine.bx (Affine.head e && choice) e.rhs = _
      cases e.rhs <;> cases Affine.head e <;> cases choice <;> rfl
    have fixed := rowSeedUnit truth zeroId (Affine.restrict e choice) one zeroUnit
    rw [h] at fixed
    obtain ⟨mid,t,start,tc⟩ := first.restrictSeed e.rhs choice _ (rowSeedUnit truth zeroId e one zeroUnit) fixed
    obtain ⟨g,u,finish,uc⟩ := (left.transport t.keep (Nat.le_refl _) (Nat.le_refl _)).guardedCongruence
      (suffix.transport t.keep (Nat.le_refl _) (Nat.le_refl _)) [(input,!choice)] (fun _ => choice)
      (by intro d hd; obtain rfl := List.mem_singleton.mp hd; simp)
      (by intro d hd; obtain rfl := List.mem_singleton.mp hd; exact safeL)
      (by intro d hd; obtain rfl := List.mem_singleton.mp hd; exact safeR) start
    refine ⟨g,t.thenDo u,finish,?_⟩
    rw [Trace.costThen]
    have count : (rowCoordinates ws (Affine.restrict e choice)).length = ws.length :=
      by simp [rowCoordinates]
    rw [count] at uc
    change u.cost ≤ parityGuardCost [(0,false)]*ws.length at uc
    omega

theorem emitFamilyAlignment (left right : Fin n → Nat) (conds : Clause) (budget : Nat)
    (step : ∀ i, ∃ g, ∃ t : Trace f g, GuardedWireEq g conds (left i) (right i) ∧ t.cost ≤ budget) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g conds) (List.ofFn left) (List.ofFn right) ∧
      t.cost ≤ n*budget := by
  induction n with
  | zero => exact ⟨f,.nil,by simp only [List.ofFn_zero]; exact .nil,by simp [Trace.cost]⟩
  | succ n ih =>
    obtain ⟨mid,t,now,tc⟩ := step 0
    obtain ⟨_,u,rest,uc⟩ := ih (fun i => left i.succ) (fun i => right i.succ) (fun i => step i.succ)
    obtain ⟨g,v,keep,vc⟩ := u.rebase mid t.keep
    refine ⟨g,t.thenDo v,?_,?_⟩
    · rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (now.keep v) (rest.mono fun _ _ h => h.elim Or.inl (fun p => Or.inr fun bit => keep _ (p bit)))
    · rw [Trace.costThen,vc,Nat.succ_mul]
      omega

/-- Connect the original hit wires of two masks across one selected
    source variable; all comparisons cite actual recorded parity gates. -/
theorem RowMask.restrictCongruence (ws : List Nat) (input : Nat) (choice : Bool)
    (rs : Affine.System) (truth zeroId : Nat)
    (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f)
    (safeL : input < loL ∨ hiL ≤ input) (safeR : input < loR ∨ hiR ≤ input)
    (l : RowMask f loL hiL ws (rs.map fun e => Affine.restrict e choice) truth zeroId a)
    (r : RowMask f loR hiR (input::ws) rs truth zeroId b) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g [(input,!choice)] a b ∧
      t.cost ≤ 5+rs.length*(112+parityGuardCost [(0,false)]*ws.length) := by
  let mapped := rs.map fun e => Affine.restrict e choice
  obtain ⟨li,_,ls,ldef,lp⟩ := l.lines
  obtain ⟨ri,_,rr,rdef,rp⟩ := r.lines
  let idx (i : Fin rs.length) : Fin mapped.length := ⟨i.val,by simp [mapped,i.isLt]⟩
  let left : Fin rs.length → Nat := fun i => li (idx i)
  let conds : Clause := [(input,!choice)]
  have step (i : Fin rs.length) :
      ∃ g, ∃ t : Trace f g, GuardedWireEq g conds (left i) (ri i) ∧ t.cost ≤ 54+parityGuardCost [(0,false)]*ws.length := by
    have lscan := ls (idx i)
    change ParityLaneScan f loL hiL (rowSeed truth zeroId mapped[(idx i).val])
      (rowCoordinates ws mapped[(idx i).val]) (left i) at lscan
    have agree : mapped[(idx i).val] = Affine.restrict rs[i.val] choice := by simp [mapped,idx]
    rw [agree] at lscan
    exact restrictParityRow ws input choice rs[i.val] truth zeroId one zeroUnit safeL safeR lscan (rr i)
  obtain ⟨mid,t,aligned,tc⟩ := emitFamilyAlignment left ri conds _ step
  have shape : List.ofFn li = List.ofFn left := by
    apply List.ext_getElem (by simp [mapped])
    intro i hl hr
    simp [left,idx]
  rw [shape] at ldef
  have leftProj (x : Nat) (hx : x ∈ List.ofFn left) : [(a,false),(x,false)] ∈ mid := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_ofFn]
    exact t.keep _ (lp (idx ⟨i,by simpa using hi⟩))
  have rightProj (x : Nat) (hx : x ∈ List.ofFn ri) : [(b,false),(x,false)] ∈ mid := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_ofFn]
    exact t.keep _ (rp ⟨i,by simpa using hi⟩)
  obtain ⟨g,u,eq,uc⟩ := guardedHitCongruence conds truth a b (t.keep _ one)
    (ldef.mono t.keep) (rdef.mono t.keep) leftProj rightProj aligned
  refine ⟨g,t.thenDo u,eq,?_⟩
  rw [Trace.costThen]
  simp only [List.length_ofFn,conds,List.length_cons,List.length_nil] at uc
  rw [show rs.length*(112+parityGuardCost [(0,false)]*ws.length) = rs.length*(54+parityGuardCost [(0,false)]*ws.length)+rs.length*58 by
    rw [← Nat.mul_add]; congr 1; omega]
  omega

end HittingXor.ER
