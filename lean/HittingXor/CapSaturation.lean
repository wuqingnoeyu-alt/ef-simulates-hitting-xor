import HittingXor.CapDouble
import HittingXor.CapBoundary

namespace HittingXor.ER

def capEqLane (s : Bool) : Circuit 3 7 :=
  .gate (0,s) (1,!s) (by simp) (by simp) <|
  .gate (0,!s) (1,s) (by simp) (by simp) <|
  .gate (3,false) (4,false) (by decide) (by decide) <|
  .gate (5,true) (2,true) (by decide) (by decide) .stop

def capEqIds (side : Fin 3) (j : Nat) : Nat :=
  (if side.val = 0 then [8,10,6,51,52,53,54]
    else if side.val = 1 then [9,10,7,55,56,57,58]
    else [16,25,5,47,48,49,50])[j]?.getD 0

private theorem eqLaneCases (side : Fin 3) : side = 0 ∨ side = 1 ∨ side = 2 := by
  have h : side.val = 0 ∨ side.val = 1 ∨ side.val = 2 := by have := side.isLt; omega
  exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

private theorem capEqRows (side : Fin 3) :
    ((capEqLane (decide (side.val < 2))).definitionRows (capEqIds side)).all
      (fun c => (boundedColumn.definitionRows id).contains c) = true := by
  rcases eqLaneCases side with rfl|rfl|rfl <;> decide

theorem boundedRealizedEqLane (ids : Nat → Nat) (side : Fin 3)
    (defs : boundedColumn.Realized f ids) :
    (capEqLane (decide (side.val < 2))).Realized f (ids ∘ capEqIds side) := by
  apply (Circuit.realizedIffRows _ _ _).mpr
  intro c hc
  rw [Circuit.definitionRowsRename] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact (Circuit.realizedIffRows _ _ _).mp defs _ (by
    rw [show ids = ids ∘ id by rfl,Circuit.definitionRowsRename]
    apply List.mem_map.mpr
    exact ⟨d,by simpa using (List.all_eq_true.mp (capEqRows side)) d hd,rfl⟩)

private theorem capEqLane.go (s : Bool) (v : Valuation) :
    (capEqLane s).evaluate v 6 = ((v 0 == v 1) && v 2) := by
  cases s <;> cases a : v 0 <;> cases b : v 1 <;> cases c : v 2 <;>
    simp [capEqLane,Circuit.evaluate,evaluateAnd,signedValue,a,b,c]

/-- Replay one equality column once both operands have the corresponding
    concrete bit and the previous flag has been proved. -/
theorem capEqLane.forwardUnit (ids : Nat → Nat) (s b : Bool)
    (p : (capEqLane s).Realized f ids)
    (left : [(ids 0,s == b)] ∈ f) (right : [(ids 1,s == b)] ∈ f)
    (seed : [(ids 2,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 6,true)] ∈ g ∧ t.cost ≤ 56 := by
  let us : Clause := [(ids 0,s == b),(ids 1,s == b),(ids 2,true)]
  let e : GateEvaluations f [] us := unitsAsGateEvaluations us (by
    intro x hx
    simp only [us,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact left
    · exact right
    · exact seed)
  let v : Valuation := fun j => if j < 2 then s == b else true
  have inputs (j : Nat) (h : j < 3) : forcedOn [] us (ids j,v j) := by
    have eq : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases eq with rfl|rfl|rfl <;> exact Or.inr (by simp [v,us])
  obtain ⟨vs,proof,sz,_,output,_⟩ := (capEqLane s).propagateRealized ids v p e inputs
  obtain ⟨g,t,all,cost⟩ := proof.trail.replayUnits
  have ev : (capEqLane s).evaluate v 6 = true := by
    rw [capEqLane.go]
    cases s <;> cases b <;> rfl
  have h : vs.length ≤ 7 := by simpa using (show vs.length+3 ≤ 3+7 from sz)
  have budget := proof.linearBudget
  exact ⟨g,t,all _ (ev ▸ output 6 (by decide) (by decide)),by omega⟩

/-- The equality state is an AND chain. Its true output forces the
    preceding state and the count bit matching the pinned bound bit. -/
theorem capEqLane.reverseUnit (ids : Nat → Nat) (s b : Bool)
    (p : (capEqLane s).Realized f ids) (right : [(ids 1,s == b)] ∈ f)
    (finish : [(ids 6,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 0,s == b)] ∈ g ∧ [(ids 2,true)] ∈ g ∧ t.cost ≤ 10 := by
  have clauses := ((capEqLane s).realizedIffRows _ _).mp p
  have a : [(ids 6,false),(ids 5,true)] ∈ f := clauses _ (by
    simp [capEqLane,Circuit.definitionRows,ext])
  have prior : [(ids 6,false),(ids 2,true)] ∈ f := clauses _ (by
    simp [capEqLane,Circuit.definitionRows,ext])
  let A : Clause := [(ids 5,true)]
  let B : Clause := [(ids 2,true)]
  let u : Trace f (B::A::f) :=
    .res (s := true) finish a (.res (s := true)
      (List.mem_cons_of_mem _ finish) (List.mem_cons_of_mem _ prior) .nil)
  have xv : A ∈ B::A::f := by simp [A,B]
  have which (j : Nat) (hj : j = 3 ∨ j = 4) :
      [(ids 5,false),(ids j,false)] ∈ f := by
    rcases hj with rfl|rfl <;> exact clauses _ (by simp [capEqLane,Circuit.definitionRows,ext])
  let clash := if b then 4 else 3
  have bad : [(ids 5,false),(ids clash,false)] ∈ f := which _ (by cases b <;> simp [clash])
  let C : Clause := [(ids clash,false)]
  let v : Trace (B::A::f) (C::B::A::f) := .res (s := true) xv (u.keep _ bad) .nil
  let pre := u.thenDo v
  have imp : [(ids clash,true),(ids 0,s == b),(ids 1,!(s == b))] ∈ f := by
    cases s <;> cases b <;> exact clauses _ (by simp [clash,capEqLane,Circuit.definitionRows,ext,flip])
  let target : Clause := [(ids clash,true),(ids 1,!(s == b)),(ids 0,s == b)]
  let ready : Trace (C::B::A::f) (target::C::B::A::f) :=
    .weak (pre.keep _ imp) (by simp [target,or_comm,or_left_comm,or_assoc]) .nil
  obtain ⟨g,t,mark,sz⟩ := stripUnitPrefix (f := target::C::B::A::f) [(ids clash,true),(ids 1,!(s == b))]
    [(ids 0,s == b)] (List.mem_cons_self ..) (by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl
      · exact ready.keep _ (List.mem_cons_self ..)
      · simpa only [flip,Bool.not_not] using ready.keep _ (pre.keep _ right))
  have one : B ∈ C::B::A::f := by simp
  refine ⟨g,pre.thenDo (ready.thenDo t),mark,t.keep _ (ready.keep _ one),?_⟩
  simp only [pre,Trace.costThen]
  have aSize : u.cost = 2 := rfl
  have bSize : v.cost = 1 := rfl
  have cSize : ready.cost = 1 := rfl
  rw [aSize,bSize,cSize]
  change t.cost ≤ 2 at sz
  omega


inductive CapEqRipple (f : Cnf) : Nat → List (Lit × Lit) → Nat → Prop
  | nil : CapEqRipple f seed [] seed
  | cons (ids : Nat → Nat) (s : Bool) :
      (capEqLane s).Realized f ids → CapEqRipple f (ids 6) rest out →
      CapEqRipple f (ids 2) (((ids 0,s),(ids 1,s))::rest) out

theorem CapEqRipple.keep (p : CapEqRipple f seed pairs out) (keep : ∀ c ∈ f, c ∈ g) :
    CapEqRipple g seed pairs out := by
  induction p with
  | nil => exact .nil
  | cons ids s gate _ ih => exact .cons ids s (gate.mono keep) ih

theorem BoundedRipple.eqLeft (p : BoundedRipple f lo hi seed xs out) :
    CapEqRipple f (seed 6) (xs.map fun x => ((x.1,true),(x.2.2,true))) (out 6) := by
  induction p with
  | nil => exact .nil
  | cons ids defs _ _ ih => exact .cons (ids ∘ capEqIds 0) true (boundedRealizedEqLane ids 0 defs) ih

theorem BoundedRipple.eqRight (p : BoundedRipple f lo hi seed xs out) :
    CapEqRipple f (seed 7) (xs.map fun x => ((x.2.1,true),(x.2.2,true))) (out 7) := by
  induction p with
  | nil => exact .nil
  | cons ids defs _ _ ih => exact .cons (ids ∘ capEqIds 1) true (boundedRealizedEqLane ids 1 defs) ih

theorem BoundedRipple.eqSumAdders (p : BoundedRipple f lo hi seed xs out) :
    ∃ a b,
      NegativeSumRipple f (seed 0) (xs.map fun x => (x.1,x.2.1)) a (out 0) ∧
      NegativeSumRipple f (seed 1) (xs.map fun x => (x.2.2,x.2.2)) b (out 1) ∧
      CapEqRipple f (seed 5) (a.zip b) (out 5) := by
  induction p with
  | nil => exact ⟨[],[],.nil,.nil,.nil⟩
  | cons ids defs _ _ ih =>
    obtain ⟨a,b,ar,br,cr⟩ := ih
    exact ⟨(ids 16,false)::a,(ids 25,false)::b,
      .cons (ids ∘ capAddLane false) (boundedRealizedAddLane ids false defs) ar,
      .cons (ids ∘ capAddLane true) (boundedRealizedAddLane ids true defs) br,
      .cons (ids ∘ capEqIds 2) false (boundedRealizedEqLane ids 2 defs) cr⟩

theorem CapEqRipple.forwardUnits (p : CapEqRipple f seed pairs out)
    (units : AlignedWires (fun (q : Lit × Lit) (b : Bool) =>
      [q.1.phase b] ∈ f ∧ [q.2.phase b] ∈ f) pairs bits)
    (initial : [(seed,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(out,true)] ∈ g ∧ t.cost ≤ 56*pairs.length := by
  cases units with
  | nil => cases p; exact ⟨f,.nil,initial,by simp [Trace.cost]⟩
  | @cons q b pairs bits head tail =>
    cases p with
    | cons ids s gate rest =>
      obtain ⟨mid,t,now,tc⟩ := capEqLane.forwardUnit ids s b gate head.1 head.2 initial
      obtain ⟨g,u,yes,uc⟩ := CapEqRipple.forwardUnits (rest.keep t.keep)
        (tail.mono (fun _ _ h => ⟨t.keep _ h.1,t.keep _ h.2⟩)) now
      exact ⟨g,t.thenDo u,yes,by rw [Trace.costThen,List.length_cons,Nat.mul_succ]; omega⟩
termination_by pairs.length
decreasing_by simp_wf; subst_vars; simp

theorem CapEqRipple.reverseUnits (p : CapEqRipple f seed pairs out)
    (rightUnits : AlignedWires (fun (q : Lit × Lit) (b : Bool) =>
      [q.2.phase b] ∈ f) pairs bits) (full : [(out,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(seed,true)] ∈ g ∧
      AlignedWires (fun (q : Lit × Lit) (b : Bool) => [q.1.phase b] ∈ g) pairs bits ∧
      t.cost ≤ 10*pairs.length := by
  induction p generalizing bits with
  | nil =>
    cases rightUnits
    exact ⟨f,.nil,full,.nil,by simp [Trace.cost]⟩
  | cons ids s gate rest ih =>
    cases rightUnits with
    | cons pin tail =>
      obtain ⟨mid,t,now,output,tc⟩ := ih tail full
      obtain ⟨g,u,head,prior,uc⟩ := capEqLane.reverseUnit ids s _ (gate.mono t.keep) (t.keep _ pin) now
      exact ⟨g,t.thenDo u,prior,.cons head (output.mono (fun _ _ h => u.keep _ h)),
        by rw [Trace.costThen,List.length_cons,Nat.mul_succ]; omega⟩


private theorem LitUnits.keep (p : LitUnits f xs bits) (keep : ∀ c ∈ f, c ∈ g) :
    LitUnits g xs bits :=
  p.mono (fun _ _ h => keep _ h)

theorem pinEqualityPullback (a b : Lit) (bit : Bool)
    (eq : GuardedLitEq f [] a b) (known : [b.phase bit] ∈ f) :
    ∃ g, ∃ t : Trace f g, [a.phase bit] ∈ g ∧ t.cost ≤ 2 := by
  rcases eq with rfl|h
  · exact ⟨f,.nil,known,by simp [Trace.cost]⟩
  let q : Clause := [b.phase (!bit),a.phase bit]
  have hq : ∀ l ∈ [a.phase bit,b.phase (!bit)], l ∈ q := by simp [q,or_comm]
  have direct : [a.phase bit,b.phase (!bit)] ∈ f := by simpa using h (!bit)
  let t : Trace f (q::f) := .weak (b := q) direct hq .nil
  have fl : flip (b.phase (!bit)) = b.phase bit := by
    obtain ⟨j,s⟩ := b
    cases s <;> cases bit <;> rfl
  obtain ⟨g,u,v,uc⟩ := stripUnitPrefix [b.phase (!bit)] [a.phase bit] (List.mem_cons_self ..)
    (by intro l hl; rw [List.mem_singleton.mp hl,fl]; exact t.keep _ known)
  exact ⟨g,t.thenDo u,v,by rw [Trace.costThen]; change 1+u.cost ≤ 2; simpa using Nat.add_le_add_left uc 1⟩

theorem LitUnits.pullback (eq : AlignedWires (GuardedLitEq f []) a b)
    (pins : LitUnits f b bits) :
    ∃ g, ∃ t : Trace f g, LitUnits g a bits ∧ t.cost ≤ 2*a.length := by
  induction eq generalizing bits with
  | nil => cases pins; exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons x y xs ys h _ ih =>
    cases pins with
    | @cons _ bit _ bits head tail =>
      obtain ⟨mid,t,now,tc⟩ := pinEqualityPullback x y bit h head
      obtain ⟨g,u,all,uc⟩ := ih tail
      obtain ⟨out,v,keep,vc⟩ := u.rebase mid t.keep
      exact ⟨out,t.thenDo v,.cons (v.keep _ now) (all.keep keep),by
        rw [Trace.costThen,vc,List.length_cons,Nat.mul_succ]; omega⟩

theorem LitUnits.zipBoth (a : LitUnits f xs bits) (b : LitUnits f ys bits) :
    AlignedWires (fun (q : Lit × Lit) bit => [q.1.phase bit] ∈ f ∧ [q.2.phase bit] ∈ f)
      (xs.zip ys) bits := by
  induction a generalizing ys with
  | nil => cases b; exact .nil
  | cons ha _ ih =>
    cases b with
    | cons hb rest => exact .cons ⟨ha,hb⟩ (ih rest)

private theorem WordUnits.asLit (pins : WordUnits f xs bits) :
    LitUnits f (xs.map fun x => (x,true)) bits := by
  simpa using pins.map (S := fun x b => [Lit.phase x b] ∈ f)
    (fun x => (x,true)) id (fun _ _ h => by simpa [Lit.phase] using h)

private theorem NegativeSumRipple.sizeOut (p : NegativeSumRipple f u xs ys v) :
    ys.length = xs.length := by induction p <;> simp_all

set_option maxRecDepth 8192 in
/-- Derive the bundled sum-equality state when the real parent
    count is saturated. No assumed equality flag shortcuts the gates. -/
theorem BoundedRipple.replayFullParent (p : BoundedRipple f lo hi seed xs out)
    (sums : SplitCount base w) (conservation : sums.Witness f (seed 0))
    (operands : xs.map (fun x => (x.1,x.2.1)) = sums.left.raw.zip sums.right.raw)
    (capBits : AlignedWires (fun (x : Nat × Nat) bit =>
      [(x.1,bit)] ∈ f ∧ [(x.2,bit)] ∈ f) (xs.map (fun x => (x.2.2,x.2.2))) (capacityBits w u))
    (clear : [(seed 1,false)] ∈ f) (init : [(seed 5,true)] ∈ f)
    (full : WordUnits f sums.parent.raw (capacityBits w (u+1))) :
    ∃ g, ∃ t : Trace f g, [(out 5,true)] ∈ g ∧ t.cost ≤ 4032*xs.length := by
  obtain ⟨a,b,l,r,comp⟩ := p.eqSumAdders
  have pos := conservation.1
  rw [← operands] at pos
  obtain ⟨g,t,match0,_,tc⟩ := l.alignPositive pos (Or.inl rfl)
  obtain ⟨g',u,match1,uc⟩ := alignSignedParent match0
    (conservation.2.mono (fun _ _ e => e.keep t))
  let fore := t.thenDo u
  have fpos := (WordUnits.keep full fore.keep).asLit
  obtain ⟨g'',v,lPins,vc⟩ := LitUnits.pullback (show AlignedWires (GuardedLitEq g' []) a
      (sums.parent.raw.map fun j => (j,true)) by
      simpa using match1.map id (fun j => (j,true)) (fun _ _ e => e)) fpos
  let before := fore.thenDo v
  obtain ⟨m,s,right,_,sc⟩ := (r.keep before).replayDouble
    (capBits.mono (fun _ _ e => ⟨before.keep _ e.1,before.keep _ e.2⟩)) (before.keep _ clear)
  rw [shiftInCapacity] at right
  let pre := before.thenDo s
  obtain ⟨out,z,yes,zc⟩ := (comp.keep pre.keep).forwardUnits
    ((lPins.keep s.keep).zipBoth right) (pre.keep _ init)
  have al := l.sizeOut
  have bl := r.sizeOut
  simp only [List.length_map] at al bl tc sc
  rw [al] at uc vc
  rw [List.length_zip,al,bl,Nat.min_self] at zc
  exact ⟨out,pre.thenDo z,yes,by simp only [pre,before,fore,Trace.costThen]; omega⟩


private theorem alignRightZip (p : LitUnits f bs bits) (as : List Lit) (len : as.length = bs.length) :
    AlignedWires (fun (q : Lit × Lit) bit => [q.2.phase bit] ∈ f) (as.zip bs) bits := by
  induction p generalizing as with
  | nil =>
    cases as with
    | nil => exact .nil
    | cons a as => simp at len
  | cons right _ ih =>
    cases as with
    | nil => simp at len
    | cons a rem =>
      exact .cons right (ih rem (by simpa using len))

private theorem zipLeftPositive (a b : List Nat) (len : a.length = b.length)
    (p : AlignedWires (fun (q : Lit × Lit) bit => [q.1.phase bit] ∈ f)
      ((a.map fun j => (j,true)).zip (b.map fun j => (j,true))) bits) :
    WordUnits f a bits := by
  induction a generalizing b bits with
  | nil => cases p; exact .nil
  | cons a as ih =>
    cases b with
    | nil => simp at len
    | cons b bs =>
      simp only [List.map_cons,List.zip_cons_cons] at p
      cases p with
      | cons h tail =>
        exact .cons (by simpa [Lit.phase] using h) (ih bs (by simpa using len) tail)

/-- Recover exact units for the actual left operand of the physical
    equality ripple. The right operand is the pinned one-hot cap. -/
theorem CapEqRipple.pullbackBound
    (p : CapEqRipple f seed ((a.map fun j => (j,true)).zip (b.map fun j => (j,true))) out)
    (width : a.length = b.length) (pins : WordUnits f b bits) (accepted : [(out,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, WordUnits g a bits ∧ t.cost ≤ 10*a.length := by
  have known := alignRightZip pins.asLit (a.map fun j => (j,true)) (by simp [width])
  obtain ⟨g,t,_,yes,tc⟩ := p.reverseUnits known accepted
  exact ⟨g,t,zipLeftPositive a b width yes,by simpa [List.length_zip,width] using tc⟩


set_option maxRecDepth 8192 in
/-- Once the two child cap units are verified by the separate adaptive
    subproofs, a full parent forces both physical child words to be full. -/
theorem BoundaryFlags.replaySaturation
    (p : BoundaryFlags f base mid hi w u sums truth lowPin parent flags)
    (counts : sums.Witness f lowPin) (one : [(truth,true)] ∈ f) (zeroBit : [(lowPin,false)] ∈ f)
    (full : WordUnits f sums.parent.raw (capacityBits w (u+1)))
    (l : [(flags 2,true)] ∈ f) (r : [(flags 3,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      WordUnits g sums.left.raw (capacityBits w u) ∧
      WordUnits g sums.right.raw (capacityBits w u) ∧ t.cost ≤ 4052*w+8 := by
  let cap := capPins w u truth lowPin
  let triples := capTriples sums.left.raw sums.right.raw cap
  have cL : cap.length = w := capPinsLength _ _ _ _
  have aL : sums.left.raw.length = w := by simp [WidthWord.raw,sums.left.length]
  have bL : sums.right.raw.length = w := by simp [WidthWord.raw,sums.right.length]
  have tL : triples.length = w := capTripleLength _ _ _ aL bL cL
  have words : triples.map (fun x => (x.1,x.2.1)) = sums.left.raw.zip sums.right.raw :=
    capTriplesAB _ _ _ (by simp only [List.length_zip,aL,bL,cL,Nat.min_self,Nat.le_refl])
  have pins : WordUnits f cap (capacityBits w u) := capPinsUnits w u truth lowPin one zeroBit
  have gatePins := capDoubleUnits sums.left.raw sums.right.raw cap _
    (by simp only [List.length_zip,aL,bL,cL,Nat.min_self,Nat.le_refl]) pins
  obtain ⟨g,t,sum,tc⟩ := p.rawRun.replayFullParent sums counts words gatePins zeroBit one full
  have state := p.retain t.keep
  obtain ⟨m,u',left,right,uc⟩ := emitChildSaturation flags state.saturationLeft state.saturationRight state.noWrap
    (t.keep _ l) (t.keep _ r) sum
  let tr := t.thenDo u'
  have after := p.retain tr.keep
  have leftLane : CapEqRipple m truth ((sums.left.raw.map fun x => (x,true)).zip
      (cap.map fun x => (x,true))) (flags 6) := by
    have x := after.rawRun.eqLeft
    rw [capTriplesALeft _ _ _ (aL.trans bL.symm)] at x
    exact x
  have rightLane : CapEqRipple m truth ((sums.right.raw.map fun x => (x,true)).zip
      (cap.map fun x => (x,true))) (flags 7) := by
    have x := after.rawRun.eqRight
    rw [capTriplesBRight _ _ _ (aL.trans bL.symm)] at x
    exact x
  have pinned := WordUnits.keep pins tr.keep
  obtain ⟨m',v,leftWord,vc⟩ := leftLane.pullbackBound (aL.trans cL.symm) pinned left
  obtain ⟨out,q,rightWord,qc⟩ := (rightLane.keep v.keep).pullbackBound (bL.trans cL.symm)
    (WordUnits.keep pinned v.keep) (v.keep _ right)
  refine ⟨out,tr.thenDo (v.thenDo q),WordUnits.keep leftWord q.keep,rightWord,?_⟩
  rw [tL] at tc
  rw [aL] at vc
  rw [bL] at qc
  simp only [tr,Trace.costThen]
  omega

end HittingXor.ER
