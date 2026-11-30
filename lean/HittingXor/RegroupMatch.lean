import HittingXor.RegroupTransport

namespace HittingXor.ER

private def raw01 (raw : List (Fin 4 → Nat)) : List (Nat × Nat) :=
  raw.map fun x => (x 0,x 1)
private def raw23 (raw : List (Fin 4 → Nat)) : List (Nat × Nat) :=
  raw.map fun x => (x 2,x 3)
private def raw02 (raw : List (Fin 4 → Nat)) : List (Nat × Nat) :=
  raw.map fun x => (x 0,x 2)
private def raw13 (raw : List (Fin 4 → Nat)) : List (Nat × Nat) :=
  raw.map fun x => (x 1,x 3)

private theorem compareSameRippleTree (seed : Nat)
    (a1 : RealizedRipple f seed x1 u1 endA) (b1 : RealizedRipple f seed x1 v1 endB)
    (a2 : RealizedRipple f seed x2 u2 endC) (b2 : RealizedRipple f seed x2 v2 endD)
    (a3 : RealizedRipple f seed (u1.zip u2) u3 endE)
    (b3 : RealizedRipple f seed (v1.zip v2) v3 endF)
    (h1 : x1.length = w) (h2 : x2.length = w) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) u3 v3 ∧ t.cost ≤ 12705*w := by
  obtain ⟨g,t,p,c⟩ := compareRippleTree seed a1 b1 a2 b2 a3 b3
    (alignSamePair f x1) (alignSamePair f x2)
  rw [List.length_zip,a1.outputLength,a2.outputLength,h1,h2,Nat.min_self] at c
  exact ⟨g,t,p,by omega⟩

private theorem witnessesLeft (raw : List (Fin 4 → Nat)) (seed : Nat)
    (native group : Fin 6 → List Nat) (ends carry : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seed (regroupOperands raw native i) (native i) (ends i))
    (layout : ∀ i, RealizedRipple f seed (regroupOperands raw group i) (group i) (carry i)) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) (native 2) (group 2) ∧ t.cost ≤ 12705*raw.length := by
  have a0 : RealizedRipple f seed (raw01 raw) (native 0) (ends 0) := real 0
  have b0 : RealizedRipple f seed (raw01 raw) (group 0) (carry 0) := layout 0
  have a1 : RealizedRipple f seed (raw23 raw) (native 1) (ends 1) := real 1
  have b1 : RealizedRipple f seed (raw23 raw) (group 1) (carry 1) := layout 1
  have a2 : RealizedRipple f seed ((native 0).zip (native 1)) (native 2) (ends 2) := real 2
  have b2 : RealizedRipple f seed ((group 0).zip (group 1)) (group 2) (carry 2) := layout 2
  exact compareSameRippleTree seed a0 b0 a1 b1 a2 b2
    (List.length_map ..) (List.length_map ..)

private theorem witnessesRight (raw : List (Fin 4 → Nat)) (seed : Nat)
    (native group : Fin 6 → List Nat) (ends carry : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seed (regroupOperands raw native i) (native i) (ends i))
    (layout : ∀ i, RealizedRipple f seed (regroupOperands raw group i) (group i) (carry i)) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) (native 5) (group 5) ∧ t.cost ≤ 12705*raw.length := by
  have a0 : RealizedRipple f seed (raw02 raw) (native 3) (ends 3) := real 3
  have b0 : RealizedRipple f seed (raw02 raw) (group 3) (carry 3) := layout 3
  have a1 : RealizedRipple f seed (raw13 raw) (native 4) (ends 4) := real 4
  have b1 : RealizedRipple f seed (raw13 raw) (group 4) (carry 4) := layout 4
  have a2 : RealizedRipple f seed ((native 3).zip (native 4)) (native 5) (ends 5) := real 5
  have b2 : RealizedRipple f seed ((group 3).zip (group 4)) (group 5) (carry 5) := layout 5
  exact compareSameRippleTree seed a0 b0 a1 b1 a2 b2
    (List.length_map ..) (List.length_map ..)

private theorem matchWithLayout (raw : List (Fin 4 → Nat)) (seed : Nat)
    (native group : Fin 6 → List Nat) (ends carry : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seed (regroupOperands raw native i) (native i) (ends i))
    (layout : ∀ i, RealizedRipple f seed (regroupOperands raw group i) (group i) (carry i))
    (both : AlignedWires (GuardedWireEq f []) (group 2) (group 5)) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) (native 2) (native 5) ∧ t.cost ≤ 25428*raw.length := by
  obtain ⟨mid,t,l,lc⟩ := witnessesLeft raw seed native group ends carry real layout
  obtain ⟨g,u,r,rc⟩ := witnessesRight raw seed native group ends carry
    (fun i => (real i).mono t.keep) (fun i => (layout i).mono t.keep)
  let together : Trace f g := t.thenDo u
  obtain ⟨out,p,fin,pc⟩ := glueRegroupEq (l.mono (fun _ _ h => h.keep u))
    (both.mono (fun _ _ h => h.keep together)) r
  have widthN := regroupWidth raw (fun _ => seed) native ends real
  rw [widthN.2.2.1,widthN.2.2.2.2.2] at pc
  exact ⟨out,together.thenDo p,fin,by simp only [together,Trace.costThen]; omega⟩

/-- The interleaved associativity witness is transferred to the exact
    outputs of the native split and regrouped trees. -/
theorem matchRealizedRegroup (raw : List (Fin 4 → Nat)) (pairs : List (Nat × Nat))
    (seedId : Nat) (native : Fin 6 → List Nat) (ends : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seedId (regroupOperands raw native i) (native i) (ends i))
    (grouping : RegroupFrames f (fun _ => seedId) raw pairs)
    (eqs : ∀ p ∈ pairs, [(p.1,false),(p.2,true)] ∈ f ∧ [(p.1,true),(p.2,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) (native 2) (native 5) ∧ t.cost ≤ 25428*raw.length := by
  obtain ⟨group,carry,layout,pairZip⟩ := regroupAsRipples grouping
  have widthG := regroupWidth raw (fun _ => seedId) group carry layout
  have both : AlignedWires (GuardedWireEq f []) (group 2) (group 5) :=
    alignedFromPairs _ _ (widthG.2.2.1.trans widthG.2.2.2.2.2.symm)
      (fun p hp => eqs p (pairZip.symm ▸ hp))
  exact matchWithLayout raw seedId native group ends carry real layout both

theorem reuseAlignedBounded (bits : AlignedWires (GuardedWireEq f []) xs ys)
    (keep : ∀ c ∈ f, (∀ l ∈ c, l.1 < n) → c ∈ g)
    (boundX : ∀ x ∈ xs, x < n) (boundY : ∀ x ∈ ys, x < n) :
    AlignedWires (GuardedWireEq g []) xs ys := by
  induction bits with
  | nil => exact .nil
  | @cons a b aa bb e tail ih =>
    apply AlignedWires.cons
    · rcases e with same | proven
      · exact Or.inl same
      · apply Or.inr
        intro bit
        apply keep _ (proven bit)
        intro l hl
        simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl
        · exact boundX _ (List.mem_cons_self ..)
        · exact boundY _ (List.mem_cons_self ..)
    · exact ih (fun x hx => boundX x (List.mem_cons_of_mem _ hx))
        (fun y hy => boundY y (List.mem_cons_of_mem _ hy))

/-- Emit associativity of the two already-realized three-adder trees:
    `(a+b)+(c+d) = (a+c)+(b+d)`, on their actual final sum wires.
    The only new gates are those of the checked regrouping witness. -/
theorem emitRegroupForRipples (raw : List (Fin 4 → Nat))
    (input : ∀ r ∈ raw, ∀ i, r i < base) (hf : Bounded base f)
    (seed : Fin base) (seedUnit : [(seed.val,false)] ∈ f)
    (native : Fin 6 → List Nat) (ends : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seed.val (regroupOperands raw native i) (native i) (ends i))
    (nativeBound : ∀ i w, w ∈ native i → w < base) :
    ∃ finish, ∃ g, ∃ e : Emission f g,
      finish = base+66*raw.length ∧ Bounded finish g ∧
      AlignedWires (GuardedWireEq g []) (native 2) (native 5) ∧
      e.cost ≤ 256+522230162*raw.length := by
  obtain ⟨finish,p,pairs,sz,len,rng,ev,g,em,bg,frames,eqs,ec⟩ :=
    emitRegroupWordsWithFrames raw input hf seed seedUnit
  obtain ⟨h,t,eq,tc⟩ := matchRealizedRegroup raw pairs seed.val native ends
    (fun i => (real i).mono em.keep) frames eqs
  obtain ⟨out,proof,arena,price,keep⟩ := t.keepArena bg
  let tail : Emission g out := .batch proof .nil
  refine ⟨finish,out,em.append tail,sz,arena,
    reuseAlignedBounded eq keep (fun w hw => by have := nativeBound 2 w hw; omega)
      (fun w hw => by have := nativeBound 5 w hw; omega),?_⟩
  simp only [tail,Emission.costAppend,Emission.cost,price]
  omega


private theorem keepWordEq (e : Emission f g) (p : GuardedWireEq f [] a b) :
    GuardedWireEq g [] a b := p.elim Or.inl (fun e' => Or.inr (fun bit => e.keep _ (e' bit)))

private theorem alignedLength {R : α → β → Prop} (p : AlignedWires R as bs) :
    as.length = bs.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem parentToSplitTree (raw : List (Fin 4 → Nat)) (seed : Nat)
    (native : Fin 6 → List Nat) (ends : Fin 6 → Nat)
    (splitSum : RealizedRipple f seed (regroupOperands raw native 2) (native 2) (ends 2))
    (parentSum : RealizedRipple f seed (parent.zip term) next finalCarry)
    (hParent : AlignedWires (GuardedWireEq f []) parent (native 0))
    (hTerm : AlignedWires (GuardedWireEq f []) term (native 1)) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) next (native 2) ∧
      t.cost ≤ 4235*(parent.zip term).length := by
  have p : RealizedRipple f seed ((native 0).zip (native 1)) (native 2) (ends 2) :=
    splitSum
  obtain ⟨g,t,e,_,c⟩ := RealizedRipple.congruence parentSum p (.inl rfl) (hParent.zip hTerm)
  exact ⟨g,t,e,c⟩

/-- A single checked conservation step. The old parent word and the incoming
    parent term are already related to their respective child sums. Derive
    the invariant for the actual updated parent and the sum of the updated
    children. Besides the bounded regrouping witness, only resolution is
    needed: no assumption about the numeric values of the parent words. -/
theorem emitParentAccumulatorStep (raw : List (Fin 4 → Nat))
    (input : ∀ r ∈ raw, ∀ i, r i < base) (hf : Bounded base f)
    (seed : Fin base) (seedUnit : [(seed.val,false)] ∈ f)
    (native : Fin 6 → List Nat) (ends : Fin 6 → Nat)
    (real : ∀ i, RealizedRipple f seed.val (regroupOperands raw native i) (native i) (ends i))
    (nativeBound : ∀ i w, w ∈ native i → w < base)
    (parentSum : RealizedRipple f seed.val (parent.zip term) next finalCarry)
    (hParent : AlignedWires (GuardedWireEq f []) parent (native 0))
    (hTerm : AlignedWires (GuardedWireEq f []) term (native 1))
    (nextBound : ∀ w ∈ next, w < base) :
    ∃ finish, ∃ g, ∃ e : Emission f g,
      finish = base+66*raw.length ∧ Bounded finish g ∧
      AlignedWires (GuardedWireEq g []) next (native 5) ∧
      e.cost ≤ 256+522234405*raw.length := by
  obtain ⟨i,m,a,sz,bm,between,ac⟩ := emitRegroupForRipples raw input hf seed seedUnit
    native ends real nativeBound
  obtain ⟨h,t,p,c⟩ := parentToSplitTree raw seed.val native ends ((real 2).mono a.keep)
    (parentSum.mono a.keep) (hParent.mono (fun _ _ eq => keepWordEq a eq))
    (hTerm.mono (fun _ _ eq => keepWordEq a eq))
  obtain ⟨out,u,done,uc⟩ := emitAlignedTrans p (between.mono (fun _ _ e => e.keep t))
  obtain ⟨g,tr,bg,tc,keep⟩ := (t.thenDo u).keepArena bm
  let tail : Emission m g := .batch tr .nil
  have nw := parentSum.outputLength
  have w := regroupWidth raw (fun _ => seed.val) native ends real
  have pw := alignedLength hParent
  have tw := alignedLength hTerm
  rw [w.1] at pw
  rw [w.2.1] at tw
  rw [List.length_zip,pw,tw,Nat.min_self] at c nw
  refine ⟨i,g,a.append tail,sz,bg,reuseAlignedBounded done keep ?_ ?_,?_⟩
  · intro n hn
    have := nextBound n hn
    omega
  · intro n hn
    have := nativeBound 5 n hn
    omega
  · simp only [tail,Emission.costAppend,Emission.cost,tc,Trace.costThen]
    omega

/-- Read four physical words columnwise, preserving all addressed IDs. -/
def quadColumns (a b c d : WidthWord base w) : List (Fin 4 → Nat) :=
  List.ofFn fun j : Fin w => fun i =>
    if i = 0 then a.ids[j.val]'(a.length.symm ▸ j.isLt)
    else if i = 1 then b.ids[j.val]'(b.length.symm ▸ j.isLt)
    else if i = 2 then c.ids[j.val]'(c.length.symm ▸ j.isLt)
    else d.ids[j.val]'(d.length.symm ▸ j.isLt)

theorem quadColumnsLength (a b c d : WidthWord base w) : (quadColumns a b c d).length = w := by
  simp [quadColumns]

theorem quadColumnsBound (a b c d : WidthWord base w) (r : Fin 4 → Nat)
    (hr : r ∈ quadColumns a b c d) (i : Fin 4) : r i < base := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
  simp only [quadColumns,List.getElem_ofFn]

  split <;> first | exact Fin.isLt _ | (split <;> first | exact Fin.isLt _ | (split <;> exact Fin.isLt _))

theorem quadColumnsPairs (a b c d : WidthWord base w) :
    let q := quadColumns a b c d
    q.map (fun x => (x 0,x 1)) = (a.ids.map Fin.val).zip (b.ids.map Fin.val) ∧
    q.map (fun x => (x 2,x 3)) = (c.ids.map Fin.val).zip (d.ids.map Fin.val) ∧
    q.map (fun x => (x 0,x 2)) = (a.ids.map Fin.val).zip (c.ids.map Fin.val) ∧
    q.map (fun x => (x 1,x 3)) = (b.ids.map Fin.val).zip (d.ids.map Fin.val) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply List.ext_getElem (by simp [quadColumnsLength,a.length,b.length,c.length,d.length])
    intro i hi hj
    simp [quadColumns,List.getElem_zip]

/-- The physical ordinary adder interface directly consumes two width
    words, without unbounded conversions or loss of the output IDs. -/
theorem realizedWidthAdder (a b : WidthWord base w) (zero : Fin base) (f : Cnf) :
    let p := buildWord (pairWords a b) zero
    RealizedRipple (p.circuit.output f) zero.val ((a.ids.map Fin.val).zip (b.ids.map Fin.val))
      (p.sum.map Fin.val) p.carry.val := by
  simpa only [pairWords,List.zip_map,Prod.map] using
    buildWordRealizedRipple (pairWords a b) zero f

end HittingXor.ER
