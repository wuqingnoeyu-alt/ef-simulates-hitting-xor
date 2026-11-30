import HittingXor.CountFamily
import HittingXor.MaskTransport
namespace HittingXor.ER

private theorem AlignedWires.appendPairs {R : α → β → Prop}
    (p : AlignedWires R xs ys) (q : AlignedWires R us vs) :
    AlignedWires R (xs++us) (ys++vs) := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

private theorem AlignedWires.takePairs {R : α → β → Prop}
    (p : AlignedWires R xs ys) (n : Nat) : AlignedWires R (xs.take n) (ys.take n) := by
  induction p generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons h _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

private theorem AlignedWires.repeatPairs {R : α → β → Prop} (h : R a b) (n : Nat) :
    AlignedWires R (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih

/-- No new gates for weighting: the single hit is placed at the same
    position, and every other position reuses the common zero pin. -/
theorem guardedWeightedWord (width shift : Nat) (z a : Fin l) (w b : Fin r)
    (zero : GuardedWireEq f conds z.val w.val) (hit : GuardedWireEq f conds a.val b.val) :
    AlignedWires (GuardedWireEq f conds) (hitWord width shift z a).raw (hitWord width shift w b).raw := by
  let R : Fin l → Fin r → Prop := fun x y => GuardedWireEq f conds x.val y.val
  have zr : R z w := zero
  have hr : R a b := hit
  have joined := ((AlignedWires.repeatPairs zr shift).appendPairs
    (AlignedWires.cons hr .nil)).appendPairs (AlignedWires.repeatPairs zr width)
  exact (joined.takePairs width).map Fin.val Fin.val (fun _ _ h => h)


theorem SourceCountTerm.restrictWeighted (ws : List Nat) (input : Nat) (choice : Bool)
    (s p : Affine.Summary) (same : Affine.advance p = s) (truth zeroId : Nat)
    (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f)
    (l : SourceCountTerm a w) (r : SourceCountTerm b w)
    (lrange : input < l.start ∨ l.finish ≤ input)
    (rrange : input < r.start ∨ r.finish ≤ input)
    (left : l.Valid f ws s truth zeroId)
    (right : r.Valid f (input::ws) p truth zeroId) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g [(input,!choice)])
        (l.count.side (branchTag choice)).raw r.count.parent.raw ∧
      t.cost ≤ 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length) := by
  obtain ⟨_,lz,_,_,lw,rw,_,_,child⟩ := left
  obtain ⟨_,rz,_,root,_,_,_,parent,_⟩ := right
  rw [same] at root parent
  obtain ⟨g,t,eq,tc⟩ := RowMask.restrictCongruence ws input choice s.rows truth zeroId one zeroUnit
    lrange rrange (child choice) parent
  have zeroCong : GuardedWireEq g [(input,!choice)] l.zero.val r.zero.val :=
    Or.inl (lz.trans rz.symm)
  have lw' : (l.count.side (branchTag choice)).raw = (hitWord w s.free l.zero (l.childHit choice)).raw := by
    cases choice
    · simpa [branchTag,SplitCount.side] using lw
    · simpa [branchTag,SplitCount.side] using rw
  refine ⟨g,t,?_,tc⟩
  rw [lw',root]
  exact guardedWeightedWord _ _ _ _ _ _ zeroCong eq

/-- The two certified source lists match in source order, not by a
    guessed permutation or by semantic equality of their final counts. -/
theorem SourceCountTerms.restrictAlignment (ws : List Nat) (input : Nat) (bit : Bool)
    (truth zeroId : Nat) (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f)
    (old : SourceCountTerms f ws truth zeroId ss (xs : List (SourceCountTerm a w)))
    (next : SourceCountTerms f (input::ws) truth zeroId ps (ys : List (SourceCountTerm b w)))
    (same : ps.map Affine.advance = ss)
    (leftSafe : ∀ t ∈ xs, input < t.start ∨ t.finish ≤ input)
    (rightSafe : ∀ t ∈ ys, input < t.start ∨ t.finish ≤ input) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (AlignedWires (GuardedWireEq g [(input,!bit)]))
        (xs.map fun x => (x.count.side (branchTag bit)).raw) (ys.map fun y => y.count.parent.raw) ∧
      t.cost ≤ (ss.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum := by
  induction old generalizing ps with
  | nil =>
    cases next with
    | nil => exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
    | cons _ _ => simp at same
  | @cons ss _ _ xs s x h _ ih =>
    cases next with
    | nil => simp at same
    | @cons ps _ _ ys p y k suffix =>
      have matchLists := List.cons.inj same
      obtain ⟨mid,t,head,tc⟩ := x.restrictWeighted ws input bit s p matchLists.1 truth zeroId one zeroUnit
        y (leftSafe _ (List.mem_cons_self ..)) (rightSafe _ (List.mem_cons_self ..)) h k
      obtain ⟨_,u,tail,uc⟩ := ih suffix matchLists.2
        (fun x hx => leftSafe x (List.mem_cons_of_mem _ hx))
        (fun y hy => rightSafe y (List.mem_cons_of_mem _ hy))
      obtain ⟨g,v,inc,vc⟩ := u.rebase mid t.keep
      refine ⟨g,t.thenDo v,?_,?_⟩
      · exact .cons (head.mono (fun _ _ eq => eq.keep v)) (tail.mono
          (fun _ _ states => states.mono (fun _ _ eq => eq.elim Or.inl (fun p => Or.inr fun d => inc _ (p d)))))
      · rw [Trace.costThen,vc]
        exact Nat.add_le_add tc uc

private theorem wordCharge (ts : List (SourceCountTerm a w)) (side : Fin 3) :
    ((ts.map fun t => (t.count.side side).raw).map List.length).sum = ts.length*w := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [ih]
    have len : (x.count.side side).raw.length = w := by simp [WidthWord.raw,(x.count.side side).length]
    rw [len,Nat.add_comm]

def singleGuardRippleCost : Nat := (2*((3*(1+3)+3)*16)+1)*11

set_option maxRecDepth 4096 in
/-- The count words on adjacent emitted layers agree under the actual
    selected coordinate. This uses neither a guessed equality of masks
    nor a semantic induction premise on the verified word. -/
theorem emitAdjacentCountAlignment (ws : List Nat) (input : Nat) (bit : Bool)
    (truth zeroId : Nat) (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f)
    (old : SourceCountTerms f ws truth zeroId ss (xs : List (SourceCountTerm a w)))
    (next : SourceCountTerms f (input::ws) truth zeroId ps (ys : List (SourceCountTerm b w)))
    (same : ps.map Affine.advance = ss)
    (leftSafe : ∀ t ∈ xs, input < t.start ∨ t.finish ≤ input)
    (rightSafe : ∀ t ∈ ys, input < t.start ∨ t.finish ≤ input)
    (safeA : input < loA ∨ hiA ≤ input) (safeB : input < loB ∨ hiB ≤ input)
    (leftFold : CountRippleFold f loA hiA zeroId
      (xs.map fun x => (x.count.side (branchTag bit)).raw) (List.replicate w zeroId) lhs)
    (rightFold : CountRippleFold f loB hiB zeroId
      (ys.map fun y => y.count.parent.raw) (List.replicate w zeroId) rhs) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g [(input,!bit)]) lhs rhs ∧
      t.cost ≤ (ss.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum+singleGuardRippleCost*(xs.length*w) := by
  obtain ⟨mid,t,terms,tc⟩ := old.restrictAlignment ws input bit truth zeroId one zeroUnit next same leftSafe rightSafe
  let guards : Clause := [(input,!bit)]
  have pin : GuardedWireEq mid guards zeroId zeroId := Or.inl rfl
  obtain ⟨g,u,out,uc⟩ := (leftFold.mono t.keep).guardedCongruence (rightFold.mono t.keep)
    guards (fun _ => bit) (by intro d hd; obtain rfl := List.mem_singleton.mp hd; simp)
    (by intro d hd; obtain rfl := List.mem_singleton.mp hd; exact safeA)
    (by intro d hd; obtain rfl := List.mem_singleton.mp hd; exact safeB)
    pin (AlignedWires.repeatPairs pin w) terms
  refine ⟨g,t.thenDo u,out,?_⟩
  rw [Trace.costThen]
  rw [wordCharge] at uc
  change u.cost ≤ singleGuardRippleCost*(xs.length*w) at uc
  exact Nat.add_le_add tc uc

/-- Preserve the actual guarded equality clauses through an arena cut. -/
private theorem alignedKeepArena
    (align : AlignedWires (GuardedWireEq f conds) xs ys)
    (keep : ∀ c ∈ f, (∀ d ∈ c, d.1 < k) → c ∈ g)
    (lb : ∀ a ∈ xs, a < m) (rb : ∀ b ∈ ys, b < k)
    (cb : ∀ c ∈ conds, c.1 < k) (up : m ≤ k) :
    AlignedWires (GuardedWireEq g conds) xs ys := by
  induction align with
  | nil => exact .nil
  | @cons a b as bs h _ ih =>
    have aB : a < k := Nat.lt_of_lt_of_le (lb a (List.mem_cons_self ..)) up
    have bB : b < k := rb b (List.mem_cons_self ..)
    refine .cons (h.elim Or.inl (fun rel => Or.inr ?_))
      (ih (fun x hx => lb x (List.mem_cons_of_mem _ hx)) (fun x hx => rb x (List.mem_cons_of_mem _ hx)))
    intro bit
    apply keep _ (rel bit)
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact cb _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact aB
      · exact bB

def boundaryTraceBudget (ss : List Affine.Summary) (depth w : Nat) : Nat :=
  (ss.map (sourceTermCost depth w)).sum+90*w+7+ss.length*(256+522234460*w)

def boundaryArenaBudget (ss : List Affine.Summary) (depth w : Nat) : Nat :=
  (ss.map (sourceTermGates depth w)).sum+11*w+ss.length*(121*w)

/-- Emit two consecutive boundaries directly from the ordinary source
    certificate and connect a chosen child count to the next parent count. -/
theorem emitAdjacentCertificateCounts (cert : Affine.Certificate n original)
    (ws : List Nat) (input : Fin base) (u : Nat) (depth : ws.length+(u+2) = n)
    (bit : Bool) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hZero : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let w := stageWordWidth n cert.flats.length
    let a := cert.flats.map (Affine.stagePlan n (u+1))
    let b := cert.flats.map (Affine.stagePlan n u)
    ∃ m k, ∃ old : SplitCount m w, ∃ next : SplitCount k w,
      ∃ g, ∃ e : Emission f g,
        base ≤ m ∧ m ≤ k ∧ Bounded k g ∧
        k ≤ base+boundaryArenaBudget a ws.length w + boundaryArenaBudget b (ws.length+1) w ∧
        old.Witness g zero.val ∧ next.Witness g zero.val ∧
        AlignedWires (GuardedWireEq g [(input.val,!bit)])
          (old.side (branchTag bit)).raw next.parent.raw ∧
        e.cost ≤ boundaryTraceBudget a ws.length w + boundaryTraceBudget b (ws.length+1) w +
          (a.map fun s => 5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum+
          singleGuardRippleCost*(cert.flats.length*w) := by
  let w := stageWordWidth n cert.flats.length
  have hp : ws.length+((u+1)+1) = n := by omega
  obtain ⟨m,oldSrc,old,g,first,bg,grow,sizeA,rangesA,rowsA,wordsA,foldA,stepsA⟩ :=
    emitCertificateBoundary cert ws (u+1) hp truth zero hTruth hZero small hf
  have hn : (input.val::ws).length+(u+1) = n := by simp only [List.length_cons]; omega
  have safe (j : Nat) (h : j ∈ input.val::ws) : j < m := by
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_of_lt_of_le input.isLt grow
    · exact Nat.lt_of_lt_of_le (small j h) grow
  obtain ⟨k,src,next,f',second,bf',up,sizeB,rangesB,rowsB,wordsB,foldB,stepsB⟩ :=
    emitCertificateBoundary cert (input.val::ws) u hn (wordUp grow truth) (wordUp grow zero)
      (first.keep _ hTruth) (first.keep _ hZero) safe bg
  let ys := oldSrc.map (fun t => t.up up)
  have oldSafe (x : SourceCountTerm k w) (hx : x ∈ ys) : input.val < x.start ∨ x.finish ≤ input.val := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (Nat.lt_of_lt_of_le input.isLt (rangesA t ht).1)
  have nextSafe (x : SourceCountTerm k w) (hx : x ∈ src) : input.val < x.start ∨ x.finish ≤ input.val :=
    Or.inl (Nat.lt_of_lt_of_le input.isLt (Nat.le_trans grow (rangesB x hx).1))
  have order : (cert.flats.map (Affine.stagePlan n u)).map Affine.advance =
      cert.flats.map (Affine.stagePlan n (u+1)) := by
    simp [List.map_map,Function.comp_def,stagePlanParent]
  have lf : CountRippleFold f' base m zero.val
      (ys.map fun x => (x.count.side (branchTag bit)).raw) (List.replicate w zero.val)
        (old.side (branchTag bit)).raw := by
    simpa [ys,List.map_map,Function.comp_def,SourceCountTerm.up] using (foldA (branchTag bit)).mono second.keep
  have rf : CountRippleFold f' m k zero.val (src.map fun y => y.count.parent.raw)
      (List.replicate w zero.val) next.parent.raw := by
    simpa [SplitCount.side] using foldB 0
  obtain ⟨_,t,align,cost⟩ := emitAdjacentCountAlignment ws input.val bit truth.val zero.val
    (second.keep _ (first.keep _ hTruth)) (second.keep _ (first.keep _ hZero))
    (rowsA.retain up second) rowsB order oldSafe nextSafe
    (Or.inl input.isLt) (Or.inl (Nat.lt_of_lt_of_le input.isLt grow)) lf rf
  obtain ⟨tail,s,bTail,costKeep,keep⟩ := t.keepArena bf'
  let trace : Emission f' tail := .batch s .nil
  have final : AlignedWires (GuardedWireEq tail [(input.val,!bit)]) (old.side (branchTag bit)).raw next.parent.raw := by
    -- Translate each retained clause at its two known word wires.
    exact alignedKeepArena align keep ((old.side (branchTag bit)).rawBound)
      next.parent.rawBound (fun d hd => by
        obtain rfl := List.mem_singleton.mp hd
        exact Nat.lt_of_lt_of_le input.isLt (Nat.le_trans grow up)) up
  refine ⟨m,k,old,next,tail,first.append (second.append trace),grow,up,bTail,?_,?_,?_,final,?_⟩
  · have la : m ≤ base+boundaryArenaBudget (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w := by
      simpa only [boundaryArenaBudget,Nat.add_assoc] using sizeA
    have lb : k ≤ m+boundaryArenaBudget (cert.flats.map (Affine.stagePlan n u)) (ws.length+1) w := by
      simpa only [boundaryArenaBudget,List.length_cons,Nat.add_assoc] using sizeB
    exact Nat.le_trans lb (Nat.add_le_add_right la _)
  · -- old retains exact physical wire IDs; no rewiring when changing the arena.
    refine ⟨wordsA.1.mono (fun c hc => trace.keep _ (second.keep _ hc)), ?_⟩
    exact alignedEmission (second.append trace) wordsA.2
  · refine ⟨wordsB.1.mono trace.keep, alignedEmission trace wordsB.2⟩
  · have len : oldSrc.length = cert.flats.length := rowsA.lengthEq.trans (List.length_map ..)
    simp only [List.length_map,len] at cost
    simp only [Emission.costAppend,trace,Emission.cost,costKeep]
    change first.cost + (second.cost + t.cost) ≤
      boundaryTraceBudget (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w +
      boundaryTraceBudget (cert.flats.map (Affine.stagePlan n u)) (ws.length+1) w +
      ((cert.flats.map (Affine.stagePlan n (u+1))).map fun s =>
        5+s.rows.length*(112+parityGuardCost [(0,false)]*ws.length)).sum+singleGuardRippleCost*(cert.flats.length*w)
    have sa : first.cost ≤ boundaryTraceBudget (cert.flats.map (Affine.stagePlan n (u+1))) ws.length w := stepsA
    have sb : second.cost ≤ boundaryTraceBudget (cert.flats.map (Affine.stagePlan n u)) (ws.length+1) w := stepsB
    rw [← Nat.add_assoc first.cost second.cost t.cost]
    have both := Nat.add_le_add (Nat.add_le_add sa sb) cost
    rw [← Nat.add_assoc _ _ (_ * _)] at both
    exact both

end HittingXor.ER
