import HittingXor.CapBoundary

namespace HittingXor.ER

def GuardedUnits (f : Cnf) (guard : Lit) (ws : List Nat) (bits : List Bool) : Prop :=
  AlignedWires (fun j b => [guard,(j,b)] ∈ f) ws bits

private theorem GuardedUnits.keep {guard : Lit} (p : GuardedUnits f guard ws bits) (keep : ∀ c ∈ f, c ∈ g) :
    GuardedUnits g guard ws bits :=
  p.mono (fun _ _ h => keep _ h)

theorem carryGuardedUnit (a b : Nat) (v : Bool) (guard : Lit)
    (eq : GuardedWireEq f [guard] a b) (pin : [(a,v)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [guard,(b,v)] ∈ g ∧ t.cost ≤ 2 := by
  rcases eq with rfl|row
  · exact ⟨_,.weak (b := [guard,(a,v)]) pin (by simp) .nil,
      List.mem_cons_self ..,by change 1 ≤ 2; decide⟩
  let reorder : Clause := [(a,!v),guard,(b,v)]
  let first : Trace f (reorder::f) := .weak (row v) (by simp [reorder,or_comm,or_left_comm,or_assoc]) .nil
  obtain ⟨g,t,goal,tc⟩ := stripUnitPrefix [(a,!v)] [guard,(b,v)] (List.mem_cons_self ..) (by
    intro x hx
    rw [List.mem_singleton.mp hx]
    simpa only [flip,Bool.not_not] using first.keep _ pin)
  exact ⟨g,first.thenDo t,goal,by rw [Trace.costThen]; change 1+t.cost ≤ 2; simpa using Nat.add_le_add_left tc 1⟩

theorem transportGuardedWord {guard : Lit} (eqs : AlignedWires (GuardedWireEq f [guard]) a b)
    (pins : WordUnits f a bs) :
    ∃ g, ∃ t : Trace f g, GuardedUnits g guard b bs ∧ t.cost ≤ 2*a.length := by
  induction eqs generalizing bs with
  | nil => cases pins; exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons x y xs ys h _ ih =>
    cases pins with
    | @cons _ bit _ bits one tail =>
      obtain ⟨mid,t,now,tc⟩ := carryGuardedUnit x y bit guard h one
      obtain ⟨_,u,more,uc⟩ := ih tail
      obtain ⟨g,p,keep,pc⟩ := u.rebase mid t.keep
      exact ⟨g,t.thenDo p,.cons (p.keep _ now) (more.keep keep),by
        rw [Trace.costThen,pc,List.length_cons,Nat.mul_succ]; omega⟩

theorem joinGuardedWords (left : GuardedUnits f (x,true) ids bs)
    (right : GuardedUnits f (x,false) ids bs) :
    ∃ g, ∃ t : Trace f g, WordUnits g ids bs ∧ t.cost ≤ 2*ids.length := by
  induction left with
  | nil => cases right; exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons a b ids bs l _ ih =>
    cases right with
    | cons r tail =>
      let unit : Clause := [(a,b)]
      let dbl : Clause := resolvent true unit unit
      let t : Trace f (unit::dbl::f) := .res (s := true) l r
        (.weak (List.mem_cons_self ..) (by simp [dbl,unit,resolvent]) .nil)
      obtain ⟨_,u,words,uc⟩ := ih tail
      obtain ⟨g,v,keep,vc⟩ := u.rebase (unit::dbl::f) t.keep
      refine ⟨g,t.thenDo v,.cons (v.keep _ (List.mem_cons_self ..)) (WordUnits.keep words keep),?_⟩
      rw [Trace.costThen,vc,List.length_cons,Nat.mul_succ]
      change 2+u.cost ≤ 2*ids.length+2
      omega

set_option maxRecDepth 8192 in
/-- Take the real saturated left/right count words, select on an original
    coordinate, and derive every next-parent unit without restarting. -/
theorem linkOriginalFullWords (flats : List Affine.System) (ws : List Nat) (u sel : Nat)
    (old : CertificateFlaggedLayer f loA mA pA hiA ws (u+1) w
      (flats.map (Affine.stagePlan n (u+1))) xa sa truth z parentA flagsA)
    (next : CertificateFlaggedLayer f loB mB pB hiB (sel::ws) u w
      (flats.map (Affine.stagePlan n u)) xb sb truth z parentB flagsB)
    (one : [(truth,true)] ∈ f) (z0 : [(z,false)] ∈ f)
    (beforeOld : sel < loA) (beforeNew : sel < loB)
    (left : WordUnits f sa.left.raw (capacityBits w (u+1)))
    (right : WordUnits f sa.right.raw (capacityBits w (u+1))) :
    let a := flats.map (Affine.stagePlan n (u+1))
    ∃ g, ∃ t : Trace f g, WordUnits g sb.parent.raw (capacityBits w (u+1)) ∧
      t.cost ≤ 2*capAdjacentCost a ws.length w+6*w := by
  dsimp only
  let a := flats.map (Affine.stagePlan n (u+1))
  let b := flats.map (Affine.stagePlan n u)
  have matchProjection : b.map Affine.advance = a := by
    simp [a,b,List.map_map,Function.comp_def,stagePlanParent]
  have oldSafe : ∀ t ∈ xa, sel < t.start ∨ t.finish ≤ sel :=
    fun t h => Or.inl (Nat.lt_of_lt_of_le beforeOld (old.termArenas t h).1)
  have newSafe : ∀ t ∈ xb, sel < t.start ∨ t.finish ≤ sel :=
    fun t h => Or.inl (Nat.lt_of_lt_of_le beforeNew (next.termArenas t h).1)
  have getAlign (bit : Bool) : ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g [(sel,!bit)]) (sa.side (branchTag bit)).raw sb.parent.raw ∧
      t.cost ≤ capAdjacentCost a ws.length w := by
    obtain ⟨mid,t,aligned,tc⟩ := emitAdjacentCountAlignment ws sel bit truth z one z0 old.sources
      next.sources matchProjection oldSafe newSafe (Or.inl beforeOld) (Or.inl beforeNew) (old.folds (branchTag bit))
      (by simpa [SplitCount.side] using next.folds 0)
    have eq : xa.length = a.length := old.sources.lengthEq
    rw [eq] at tc
    change t.cost ≤
      (a.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum+
      singleGuardRippleCost*(a.length*w) at tc
    exact ⟨mid,t,aligned,by unfold capAdjacentCost; omega⟩
  obtain ⟨mid,t,l,tc⟩ := getAlign false
  have lx : AlignedWires (GuardedWireEq mid [(sel,true)]) sa.left.raw sb.parent.raw := by
    simpa [SplitCount.side,branchTag] using l
  obtain ⟨mid',u,ls,uc⟩ := transportGuardedWord lx (WordUnits.keep left t.keep)
  let head := t.thenDo u
  obtain ⟨g,r,rr,rc⟩ := getAlign true
  obtain ⟨g',v,keep,vc⟩ := r.rebase mid' head.keep
  have newEq : AlignedWires (GuardedWireEq g' [(sel,!true)])
      (sa.side (branchTag true)).raw sb.parent.raw :=
    rr.mono (fun _ _ h => h.imp_right (fun k b => keep _ (k b)))
  have rx : AlignedWires (GuardedWireEq g' [(sel,false)]) sa.right.raw sb.parent.raw := by
    simpa [SplitCount.side,branchTag] using newEq
  let before := head.thenDo v
  obtain ⟨g'',p,rs,pc⟩ := transportGuardedWord rx (WordUnits.keep right before.keep)
  obtain ⟨out,q,pins,qc⟩ := joinGuardedWords (ls.keep (v.thenDo p).keep) rs
  have lw : sa.left.raw.length = w := by simp [WidthWord.raw,sa.left.length]
  have rw' : sa.right.raw.length = w := by simp [WidthWord.raw,sa.right.length]
  have pw : sb.parent.raw.length = w := by simp [WidthWord.raw,sb.parent.length]
  rw [lw] at uc
  rw [rw'] at pc
  rw [pw] at qc
  refine ⟨out,before.thenDo (p.thenDo q),pins,?_⟩
  simp only [before,head,Trace.costThen,vc]
  change t.cost+u.cost+r.cost+(p.cost+q.cost) ≤ 2*capAdjacentCost a ws.length w+6*w
  omega

end HittingXor.ER
