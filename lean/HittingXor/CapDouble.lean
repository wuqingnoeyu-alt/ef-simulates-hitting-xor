import HittingXor.CapSumAlign
import HittingXor.RootBoundary
import HittingXor.RegroupTransport

namespace HittingXor.ER

private theorem negSumAdder.replay (ids : Nat → Nat) (a b c : Bool)
    (p : negSumAdder.Realized f ids)
    (ha : [(ids 0,a)] ∈ f) (hb : [(ids 1,b)] ∈ f) (hc : [(ids 2,c)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 8,!(addBit a b c).1)] ∈ g ∧
      [(ids 12,(addBit a b c).2)] ∈ g ∧ t.cost ≤ 104 := by
  let v : Valuation := fun j => if j = 0 then a else if j = 1 then b else c
  let us : Clause := [(ids 0,a),(ids 1,b),(ids 2,c)]
  let seeds : GateEvaluations f [] us := unitsAsGateEvaluations us (fun u hu => by
    simp [us] at hu
    rcases hu with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc)
  have inputs (j : Nat) (hj : j < 3) : forcedOn [] us (ids j,v j) := by
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [us,forcedOn,v]
  obtain ⟨vs,ev,len,_,out,_⟩ := negSumAdder.propagateRealized ids v p seeds inputs
  obtain ⟨g,t,unit,tc⟩ := ev.trail.replayUnits
  have h := negSumAdderBits v
  simp [v] at h
  have bnd := ev.linearBudget
  refine ⟨g,t,?_,?_,?_⟩
  · have e := congrArg (!·) (congrArg Prod.fst h)
    simp only [Bool.not_not] at e
    exact e ▸ unit _ (out 8 (by decide) (by decide))
  · exact (congrArg Prod.snd h) ▸ unit _ (out 12 (by decide) (by decide))
  · have : us.length = 3 := rfl
    omega

def shiftIn (c : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => c :: shiftIn b bs

def LitUnits (f : Cnf) (xs : List Lit) (bs : List Bool) : Prop :=
  AlignedWires (fun x b => [x.phase b] ∈ f) xs bs

/-- Evaluate the existing doubling gates on pinned cap bits. In each
    column the incoming carry is the sum bit and the operand becomes the
    outgoing carry. Every emitted unit uses the actual complemented bit. -/
theorem NegativeSumRipple.replayDouble
    (p : NegativeSumRipple f carry xs out last)
    (data : AlignedWires (fun (x : Nat×Nat) b => [(x.1,b)] ∈ f ∧ [(x.2,b)] ∈ f) xs bs) (c : [(carry,cin)] ∈ f) :
    ∃ g, ∃ t : Trace f g, LitUnits g out (shiftIn cin bs) ∧
      [(last,bs.getLastD cin)] ∈ g ∧ t.cost ≤ 104*xs.length := by
  cases data with
  | nil =>
    cases p
    exact ⟨f,.nil,.nil,c,by simp [Trace.cost]⟩
  | @cons x a xs bs hit tail =>
    cases p with
    | cons ids defs rest =>
      obtain ⟨mid,t,hs,hcarry,tc⟩ := negSumAdder.replay ids a a cin defs hit.1 hit.2 c
      have col : addBit a a cin = (cin,a) := by cases a <;> cases cin <;> decide
      rw [col] at hs hcarry
      have sh : [Lit.phase (ids 8,false) cin] ∈ mid := by
        cases cin <;> exact hs
      obtain ⟨g,u,result,exit,uc⟩ := NegativeSumRipple.replayDouble
        (rest.keep t) (tail.mono (fun _ _ h => ⟨t.keep _ h.1,t.keep _ h.2⟩)) hcarry
      refine ⟨g,t.thenDo u,.cons (u.keep _ sh) result,?_,?_⟩
      · cases bs <;> simpa [List.getLastD] using exit
      · rw [Trace.costThen,List.length_cons,Nat.mul_succ]
        omega
termination_by xs.length
decreasing_by simp_wf; subst_vars; simp

/-- two pinned values are already enough to derive signed equality;
    no extra equivalence gate or valuation assumption is introduced. -/
theorem GuardedLitEq.fromUnits (a b : Lit) (v : Bool)
    (left : [Lit.phase a v] ∈ f) (right : [Lit.phase b v] ∈ f) :
    ∃ g, ∃ t : Trace f g, GuardedLitEq g [] a b ∧ t.cost ≤ 2 := by
  let A := [Lit.phase a true,Lit.phase b false]
  let B := [Lit.phase a false,Lit.phase b true]
  have one : ∃ g, ∃ t : Trace f g, A ∈ g ∧ t.cost ≤ 1 := by
    cases v
    · exact ⟨_,.weak (b := A) right (by simp [A]) .nil,List.mem_cons_self ..,Nat.le_refl _⟩
    · exact ⟨_,.weak (b := A) left (by simp [A]) .nil,List.mem_cons_self ..,Nat.le_refl _⟩
  obtain ⟨g,t,ha,tc⟩ := one
  have insert : ∃ c ∈ g, ∀ l ∈ c, l ∈ B := by
    cases v
    · exact ⟨_,t.keep _ left,by simp [B]⟩
    · exact ⟨_,t.keep _ right,by simp [B]⟩
  obtain ⟨d,hd,sub⟩ := insert
  let u : Trace g (B::g) := .weak (b := B) hd sub .nil
  refine ⟨_,t.thenDo u,Or.inr ?_,?_⟩
  · intro bit
    cases bit
    · exact u.keep _ ha
    · exact List.mem_cons_self ..
  · rw [Trace.costThen]
    change t.cost+1 ≤ 2
    omega


private theorem capacityTruncate (w u : Nat) :
    (capacityBits (w+1) u).take w = capacityBits w u := by
  induction w generalizing u with
  | zero => rfl
  | succ w ih =>
    cases u with
    | zero => simp [capacityBits,List.take_replicate]
    | succ u => simp [capacityBits,ih]

private theorem shiftInTake (xs : List Bool) (c : Bool) :
    shiftIn c xs = (c::xs).take xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [shiftIn,ih]

theorem shiftInCapacity (w u : Nat) :
    shiftIn false (capacityBits w u) = capacityBits w (u+1) := by
  rw [shiftInTake,capacityBitsLength]
  cases w with
  | zero => rfl
  | succ w => simp [capacityBits,capacityTruncate]

theorem LitUnits.alignPinned (h : LitUnits f xs bs) (j : LitUnits f ys bs) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedLitEq g []) xs ys ∧
      t.cost ≤ 2*xs.length := by
  induction h generalizing ys with
  | nil =>
    cases j
    exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons a bit xs bs unit _ ih =>
    cases j with
    | @cons b _ ys _ ref tail =>
      obtain ⟨mid,t,eq,tc⟩ := GuardedLitEq.fromUnits a b bit unit ref
      obtain ⟨_,u,rest,uc⟩ := ih tail
      obtain ⟨g,q,inc,qc⟩ := u.rebase mid t.keep
      refine ⟨g,t.thenDo q,.cons (eq.keep q) ?_,?_⟩
      · exact rest.mono (fun _ _ e => e.imp_right (fun p bit => inc _ (p bit)))
      · rw [Trace.costThen,qc,List.length_cons,Nat.mul_succ]
        omega

private theorem WordUnits.asPositive (p : WordUnits f xs bs) :
    LitUnits f (xs.map fun x => (x,true)) bs := by
  simpa using p.map (S := fun x b => [Lit.phase x b] ∈ f)
    (fun x => (x,true)) id (fun x b h => by simpa [Lit.phase] using h)

private theorem NegativeSumRipple.outputLength (p : NegativeSumRipple f c xs out tail) :
    out.length = xs.length := by induction p <;> simp_all


private theorem AlignedWires.lengths (p : AlignedWires R xs ys) :
    xs.length = ys.length := by induction p <;> simp_all

/-- Syntactically connect the bounded sum flag to the ordinary comparator
    on the actual parent count and its one-hot cap. The cap proof follows
    the existing doubling gates rather than assuming a comparison flag. -/
theorem BoundedRipple.alignParentFlag (p : BoundedRipple f lo hi seed xs out)
    (sums : SplitCount base w) (conservation : sums.Witness f (seed 0))
    (operands : xs.map (fun x => (x.1,x.2.1)) = sums.left.raw.zip sums.right.raw)
    (capBits : AlignedWires (fun (x : Nat × Nat) bit =>
      [(x.1,bit)] ∈ f ∧ [(x.2,bit)] ∈ f) (xs.map (fun x => (x.2.2,x.2.2))) (capacityBits w u))
    (clear : [(seed 1,false)] ∈ f)
    (bigger : WordUnits f parentCap (capacityBits w (u+1)))
    (q : CapRipple f loR hiR cmpSeed
      ((sums.parent.raw.map fun x => (x,true)).zip (parentCap.map fun x => (x,true))) cmpOut)
    (sameSeed : GuardedWireEq f [] (seed 4) cmpSeed)
    (apart : hi ≤ loR ∨ hiR ≤ lo) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g [] (out 4) cmpOut ∧
      [(out 1,(capacityBits w u).getLastD false)] ∈ g ∧ t.cost ≤ 6671*xs.length := by
  obtain ⟨a,b,mid,t,comp,double,first,tc⟩ := p.alignParentSum sums conservation operands
  obtain ⟨mid',r,db,exit,rc⟩ := double.replayDouble
    (capBits.mono (fun _ _ h => ⟨t.keep _ h.1,t.keep _ h.2⟩)) (t.keep _ clear)
  rw [shiftInCapacity] at db
  let front := t.thenDo r
  obtain ⟨incl,alig,second,ac⟩ := db.alignPinned (WordUnits.keep bigger front.keep).asPositive
  let init := front.thenDo alig
  have left : AlignedWires (GuardedLitEq incl []) a (sums.parent.raw.map fun x => (x,true)) :=
    by simpa using first.map id (fun x => (x,true)) (fun _ _ h => (h.keep r).keep alig)
  obtain ⟨g,v,inj,vc⟩ := (comp.retain (r.thenDo alig).keep (Nat.le_refl _) (Nat.le_refl _)).congruence
    (q.retain init.keep (Nat.le_refl _) (Nat.le_refl _)) apart [] (fun _ => false) (by simp)
    (by simp) ((sameSeed.keep t).keep r |>.keep alig) (left.zip second)
  simp only [List.length_map] at rc
  have blen : b.length = xs.length := by rw [double.outputLength,List.length_map]
  have alen : a.length = xs.length := by
    have hl : a.length = sums.parent.raw.length := first.lengths
    rw [hl]
    have hp : sums.parent.raw.length = w := by simp [WidthWord.raw,sums.parent.length]
    have hw : xs.length = w := by
      simpa using capBits.lengths
    exact hp.trans hw.symm
  rw [blen] at ac
  rw [List.length_zip,alen,blen,Nat.min_self] at vc
  change v.cost ≤ 2695*xs.length at vc
  exact ⟨g,init.thenDo v,inj,v.keep _ (alig.keep _ exit),by simp only [init,front,Trace.costThen]; omega⟩

end HittingXor.ER
