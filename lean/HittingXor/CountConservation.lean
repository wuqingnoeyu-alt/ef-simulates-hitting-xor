import HittingXor.RegroupMatch
import HittingXor.CountUnits
import HittingXor.GuardedRipple
namespace HittingXor.ER

theorem widthWordIdsUp (a : WidthWord base w) (h : base ≤ next) :
    (a.up h).ids.map Fin.val = a.ids.map Fin.val := by
  simp [WidthWord.up,List.map_map,Function.comp_def,wordUp]

/-- Emit the same physical adder used by countFromHits and expose the
    original output word and exact terminal carry. -/
theorem emitWidthAdder (a b : WidthWord base w) (zero : Fin base) (hf : Bounded base f) :
    ∃ k, ∃ out : WidthWord k w, ∃ carry : Fin k, ∃ g, ∃ e : Emission f g,
      k = base+11*w ∧ Bounded k g ∧
      RangedRipple g base k zero.val ((a.ids.map Fin.val).zip (b.ids.map Fin.val))
        (out.ids.map Fin.val) carry.val ∧ e.cost = 11*w := by
  let p := buildWord (pairWords a b) zero
  have k : p.finish = base+11*w := p.size.trans (by rw [pairWordsSize])
  have seq := p.circuit.emitCost hf
  refine ⟨p.finish,⟨p.sum,p.count.trans (pairWordsSize _ _)⟩,p.carry,
    p.circuit.output f,p.circuit.emit hf,k,p.circuit.outputBound hf,
    ?_,?_⟩
  · simpa only [pairWords,List.zip_map,Prod.map] using buildWordRangedRipple (pairWords a b) zero f
  · omega


/-- A parent word and its two component words, with a real ripple computing
    the pair sum and derivations aligning this sum with the parent. -/
structure SplitCount (base width : Nat) where
  parent : WidthWord base width
  left : WidthWord base width
  right : WidthWord base width
  pair : WidthWord base width
  carry : Fin base

def WidthWord.raw (p : WidthWord base width) : List Nat := p.ids.map Fin.val

@[simp] theorem WidthWord.rawUp (p : WidthWord base width) (h : base ≤ k) :
    (p.up h).raw = p.raw := widthWordIdsUp p h

theorem WidthWord.rawBound (p : WidthWord base width) : ∀ x ∈ p.raw, x < base := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem alignedEmission (e : Emission f g)
    (h : AlignedWires (GuardedWireEq f []) a b) :
    AlignedWires (GuardedWireEq g []) a b :=
  h.mono fun _ _ p => p.elim Or.inl (fun q => Or.inr fun bit => e.keep _ (q bit))

def SplitCount.up (s : SplitCount b w) (h : b ≤ k) : SplitCount k w :=
  ⟨s.parent.up h,s.left.up h,s.right.up h,s.pair.up h,wordUp h s.carry⟩

def SplitCount.Witness (s : SplitCount b w) (f : Cnf) (seed : Nat) : Prop :=
  RealizedRipple f seed (s.left.raw.zip s.right.raw) s.pair.raw s.carry.val ∧
  AlignedWires (GuardedWireEq f []) s.parent.raw s.pair.raw

theorem SplitCount.retain (s : SplitCount b w) (h : b ≤ k) (e : Emission f g)
    (wit : s.Witness f seed) : (s.up h).Witness g seed := by
  simpa only [SplitCount.Witness,SplitCount.up,WidthWord.rawUp,wordUp] using
    And.intro (wit.1.mono e.keep) (alignedEmission e wit.2)

private def lanes (a b c d e f : α) (i : Fin 6) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else
  if i = 3 then d else if i = 4 then e else f

private theorem allSlots (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  have h := i.isLt
  have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases v with h0|h1|h2|h3|h4|h5 <;>
    first | exact Or.inl (Fin.ext h0) | exact Or.inr (Or.inl (Fin.ext h1)) |
      exact Or.inr (Or.inr (Or.inl (Fin.ext h2))) |
      exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3)))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h5)))))

/-- The typed adder outputs share the exact circuit word IDs. This small
    adapter instantiates the verified regroup proof without unfolding
    all of the adders in the surrounding construction. -/
private theorem advanceSplitProof (old term next : SplitCount base w) (middle : WidthWord base w)
    (cm cp cl cr : Fin base) (zero : Fin base) (hf : Bounded base f)
    (hz : [(zero.val,false)] ∈ f)
    (a : old.Witness f zero.val) (b : term.Witness f zero.val)
    (p : RealizedRipple f zero.val (old.parent.raw.zip term.parent.raw) next.parent.raw cp.val)
    (l : RealizedRipple f zero.val (old.left.raw.zip term.left.raw) next.left.raw cl.val)
    (r : RealizedRipple f zero.val (old.right.raw.zip term.right.raw) next.right.raw cr.val)
    (s : RealizedRipple f zero.val (old.pair.raw.zip term.pair.raw) middle.raw cm.val)
    (t : RealizedRipple f zero.val (next.left.raw.zip next.right.raw) next.pair.raw next.carry.val) :
    ∃ k, ∃ g, ∃ e : Emission f g, ∃ up : base ≤ k,
      k = base+66*w ∧ Bounded k g ∧ (next.up up).Witness g zero.val ∧
      e.cost ≤ 256+522234405*w := by
  let q := quadColumns old.left old.right term.left term.right
  let words := lanes old.pair term.pair middle next.left next.right next.pair
  let ends := lanes old.carry term.carry cm cl cr next.carry
  have eqs := quadColumnsPairs old.left old.right term.left term.right
  have runs (i : Fin 6) :
      RealizedRipple f zero.val (regroupOperands q (fun i => (words i).raw) i)
        (words i).raw (ends i).val := by
    rcases allSlots i with rfl|rfl|rfl|rfl|rfl|rfl
    · change RealizedRipple f zero.val (q.map fun x => (x 0,x 1)) old.pair.raw old.carry.val
      rw [eqs.1]
      exact a.1
    · change RealizedRipple f zero.val (q.map fun x => (x 2,x 3)) term.pair.raw term.carry.val
      rw [eqs.2.1]
      exact b.1
    · exact s
    · change RealizedRipple f zero.val (q.map fun x => (x 0,x 2)) next.left.raw cl.val
      rw [eqs.2.2.1]
      exact l
    · change RealizedRipple f zero.val (q.map fun x => (x 1,x 3)) next.right.raw cr.val
      rw [eqs.2.2.2]
      exact r
    · exact t
  obtain ⟨k,g,e,ks,hg,eq,c⟩ :=
    emitParentAccumulatorStep q (quadColumnsBound old.left old.right term.left term.right)
      hf zero hz (fun i => (words i).raw) (fun i => (ends i).val) runs
      (fun i => (words i).rawBound) p a.2 b.2 next.parent.rawBound
  rw [quadColumnsLength] at ks c
  let up : base ≤ k := by omega
  have final : next.Witness g zero.val := ⟨t.mono e.keep,eq⟩
  exact ⟨k,g,e,up,ks,hg,next.retain up (Emission.nil (f := g)) final,c⟩


def SplitCount.side (s : SplitCount b w) (i : Fin 3) : WidthWord b w :=
  if i = 0 then s.parent else if i = 1 then s.left else s.right

@[simp] theorem SplitCount.sideUp (s : SplitCount b w) (i : Fin 3) (h : b ≤ k) :
    ((s.up h).side i).raw = (s.side i).raw := by
  unfold SplitCount.side
  split <;> (first | exact WidthWord.rawUp _ _ | (split <;> exact WidthWord.rawUp _ _))

private theorem threeSlots (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  have v : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases v with h0|h1|h2
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Fin.ext h2))

/-- Exposes the actual source terms and chronological carry-chain adders,
    rather than only stating an equality of the three final words. -/
inductive CountRippleFold (f : Cnf) (lo hi seed : Nat) :
    List (List Nat) → List Nat → List Nat → Prop
  | nil : CountRippleFold f lo hi seed [] initial initial
  | cons : RangedRipple f lo hi seed (a.zip term) b carry →
      CountRippleFold f lo hi seed rest b last → CountRippleFold f lo hi seed (term::rest) a last

theorem CountRippleFold.widen (r : CountRippleFold f lo hi seed terms initial final)
    (low : lo' ≤ lo) (high : hi ≤ hi') : CountRippleFold f lo' hi' seed terms initial final := by
  induction r with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.widen low high) ih

theorem CountRippleFold.mono (r : CountRippleFold f lo hi seed terms initial final)
    (keep : ∀ c ∈ f, c ∈ g) : CountRippleFold g lo hi seed terms initial final := by
  induction r with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.mono keep) ih

set_option maxHeartbeats 600000 in
/-- Compare the actual count accumulators after selecting a branch. Every
    transition refers to the outputs already used by the next addition. -/
theorem CountRippleFold.guardedCongruence
    (a : CountRippleFold f loA hiA seedA xs iniA outA)
    (b : CountRippleFold f loB hiB seedB ys iniB outB)
    (conds : Clause) (v : Valuation) (fixed : ∀ d ∈ conds, v d.1 = !d.2)
    (safeA : ∀ d ∈ conds, d.1 < loA ∨ hiA ≤ d.1)
    (safeB : ∀ d ∈ conds, d.1 < loB ∨ hiB ≤ d.1)
    (pin : GuardedWireEq f conds seedA seedB)
    (ini : AlignedWires (GuardedWireEq f conds) iniA iniB)
    (terms : AlignedWires (AlignedWires (GuardedWireEq f conds)) xs ys) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g conds) outA outB ∧
      t.cost ≤ ((2*((3*(conds.length+3)+3)*16)+1)*11)*(xs.map List.length).sum := by
  cases terms with
  | nil =>
    cases a; cases b
    exact ⟨f,.nil,ini,by simp [Trace.cost]⟩
  | @cons x y tailX tailY same rest =>
    cases a with
    | cons addA tailA =>
      cases b with
      | cons addB tailB =>
        obtain ⟨mid,t,aligned,_,tc⟩ := SafeRipple.congruence
          (addA conds safeA) (addB conds safeB) v fixed pin (ini.zip same)
        obtain ⟨g,u,last,uc⟩ := CountRippleFold.guardedCongruence
          (tailA.mono t.keep) (tailB.mono t.keep) conds v fixed safeA safeB
          (pin.keep t) aligned (rest.mono fun _ _ h => h.mono fun _ _ p => p.keep t)
        refine ⟨g,t.thenDo u,last,?_⟩
        rw [Trace.costThen]
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        have len : (iniA.zip x).length ≤ x.length := by rw [List.length_zip]; exact Nat.min_le_right ..
        exact Nat.add_le_add (Nat.le_trans tc (Nat.mul_le_mul_left _ len)) uc
termination_by xs.length
decreasing_by simp_wf <;> simp_all

/-- Emit the five real adders in one accumulator update. The old pair ripple
    is reused, and the new pair ripple is returned for the next update. -/
theorem emitSplitCountStep (old term : SplitCount base w) (zero : Fin base) (hf : Bounded base f)
    (hz : [(zero.val,false)] ∈ f) (a : old.Witness f zero.val) (b : term.Witness f zero.val) :
    ∃ k, ∃ next : SplitCount k w, ∃ g, ∃ e : Emission f g,
      k = base+121*w ∧ Bounded k g ∧ next.Witness g zero.val ∧
      (∀ i, ∃ carry, RangedRipple g base k zero.val ((old.side i).raw.zip (term.side i).raw)
        (next.side i).raw carry) ∧ e.cost ≤ 256+522234460*w := by
  obtain ⟨p,par,pc,gp,ep,sp,bp,hp,vp⟩ := emitWidthAdder old.parent term.parent zero hf
  have upP : base ≤ p := by omega
  obtain ⟨l,left,lc,gl,el,sl,bl,hl,vl⟩ :=
    emitWidthAdder (old.left.up upP) (term.left.up upP) (wordUp upP zero) bp
  have upL : base ≤ l := by omega
  obtain ⟨r,right,rc,gr,er,sr,br,hr,vr⟩ :=
    emitWidthAdder (old.right.up upL) (term.right.up upL) (wordUp upL zero) bl
  have upR : base ≤ r := by omega
  obtain ⟨s,middle,mc,gs,es,ss,bs,hs,vs⟩ :=
    emitWidthAdder (old.pair.up upR) (term.pair.up upR) (wordUp upR zero) br
  have upS : base ≤ s := by omega
  have lS : l ≤ s := by omega
  have rS : r ≤ s := by omega
  obtain ⟨t,pair,tc,gt,et,st,bt,ht,vt⟩ :=
    emitWidthAdder (left.up lS) (right.up rS) (wordUp upS zero) bs
  have upT : base ≤ t := by omega
  let hPar : p ≤ t := by omega
  let hLeft : l ≤ t := by omega
  let hRight : r ≤ t := by omega
  let hMid : s ≤ t := by omega
  let next : SplitCount t w := ⟨par.up hPar,left.up hLeft,right.up hRight,pair,tc⟩
  let head := ep.append (el.append (er.append (es.append et)))
  let keep : ∀ d ∈ f, d ∈ gt := head.keep
  have rp : RangedRipple gt base p zero.val ((old.up upT).parent.raw.zip (term.up upT).parent.raw)
      next.parent.raw (wordUp hPar pc).val := by
    simpa only [SplitCount.up,next,WidthWord.raw,wordUp,widthWordIdsUp] using
      hp.mono (el.append (er.append (es.append et))).keep
  have rl : RangedRipple gt p l zero.val ((old.up upT).left.raw.zip (term.up upT).left.raw)
      next.left.raw (wordUp hLeft lc).val := by
    simpa only [SplitCount.up,next,WidthWord.raw,wordUp,widthWordIdsUp] using
      hl.mono (er.append (es.append et)).keep
  have rr : RangedRipple gt l r zero.val ((old.up upT).right.raw.zip (term.up upT).right.raw)
      next.right.raw (wordUp hRight rc).val := by
    simpa only [SplitCount.up,next,WidthWord.raw,wordUp,widthWordIdsUp] using hr.mono (es.append et).keep
  have rs : RangedRipple gt r s zero.val ((old.up upT).pair.raw.zip (term.up upT).pair.raw)
      (middle.up hMid).raw (wordUp hMid mc).val := by
    simpa only [SplitCount.up,WidthWord.raw,wordUp,widthWordIdsUp] using hs.mono et.keep
  have rt : RangedRipple gt s t zero.val (next.left.raw.zip next.right.raw)
      next.pair.raw next.carry.val := by
    simpa only [next,WidthWord.raw,wordUp,widthWordIdsUp] using ht
  obtain ⟨k,g,e,up,sz,bg,proved,c⟩ :=
    advanceSplitProof (old.up upT) (term.up upT) next (middle.up hMid)
      (wordUp hMid mc) (wordUp hPar pc) (wordUp hLeft lc) (wordUp hRight rc)
      (wordUp upT zero) bt (keep _ hz) (old.retain upT head a) (term.retain upT head b)
      rp.realized rl.realized rr.realized rs.realized rt.realized
  refine ⟨k,next.up up,g,head.append e,by omega,bg,proved,?_,?_⟩
  · intro i
    rw [next.sideUp i up]
    rcases threeSlots i with rfl|rfl|rfl
    · exact ⟨_,by simpa [SplitCount.side,SplitCount.up] using ((rp.mono e.keep).widen (Nat.le_refl _) (by omega))⟩
    · exact ⟨_,by simpa [SplitCount.side,SplitCount.up] using ((rl.mono e.keep).widen upP (by omega))⟩
    · exact ⟨_,by simpa [SplitCount.side,SplitCount.up] using ((rr.mono e.keep).widen upL (by omega))⟩
  · simp only [head,Emission.costAppend]
    omega


/-- One chronological traversal of the term list. No earlier proof or
    accumulator is rebuilt: all updates reuse the previous physical pair. -/
theorem emitSplitCountFold (terms : List (SplitCount base w)) (initial : SplitCount base w)
    (zero : Fin base) (hf : Bounded base f) (hz : [(zero.val,false)] ∈ f)
    (first : initial.Witness f zero.val) (known : ∀ a ∈ terms, a.Witness f zero.val) :
    ∃ k, ∃ out : SplitCount k w, ∃ g, ∃ e : Emission f g,
      k = base+terms.length*(121*w) ∧ Bounded k g ∧ out.Witness g zero.val ∧
      (∀ i, CountRippleFold g base k zero.val (terms.map (fun a => (a.side i).raw))
        (initial.side i).raw (out.side i).raw) ∧
      e.cost ≤ terms.length*(256+522234460*w) := by
  cases terms with
  | nil => exact ⟨base,initial,f,.nil,by simp,hf,first,fun _ => .nil,by simp [Emission.cost]⟩
  | cons a rest =>
    obtain ⟨m,s,g,e,sz,bg,step,real,ec⟩ := emitSplitCountStep initial a zero hf hz first
      (known a (List.mem_cons_self ..))
    have up : base ≤ m := by omega
    let rest' := rest.map (fun a => a.up up)
    have same (a : SplitCount m w) (ha : a ∈ rest') : a.Witness g (wordUp up zero).val := by
      obtain ⟨old,hm,rfl⟩ := List.mem_map.mp (show a ∈ rest.map (fun a => a.up up) from ha)
      exact old.retain up e (known _ (List.mem_cons_of_mem _ hm))
    obtain ⟨k,out,h,t,ks,bh,finish,trail,tc⟩ := emitSplitCountFold rest' s (wordUp up zero)
      bg (e.keep _ hz) step same
    have hlen : rest'.length = rest.length := List.length_map ..
    rw [hlen] at ks tc
    refine ⟨k,out,h,e.append t,?_,bh,finish,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro i
      obtain ⟨_,p⟩ := real i
      have eq : rest'.map (fun a => (a.side i).raw) = rest.map (fun a => (a.side i).raw) := by
        simp [rest',List.map_map,Function.comp_def]
      exact .cons ((p.mono t.keep).widen (Nat.le_refl _) (by omega)) (eq ▸ (trail i).widen up (Nat.le_refl _))
    · simp only [Emission.costAppend,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
termination_by terms.length
decreasing_by simp_wf; simp_all [rest']


private theorem allFalseRipple (xs : List α) :
    (Word.ripple (xs.map (fun _ => false)) (xs.map (fun _ => false)) false).1 =
      xs.map (fun _ => false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change false :: (Word.ripple (xs.map (fun _ => false)) (xs.map (fun _ => false)) false).1 =
      false :: xs.map (fun _ => false)
    rw [ih]

private theorem memMapFalse {v : α → Bool} {xs : List α} {ys : List β}
    (eq : xs.map v = ys.map (fun _ => false)) (i : α) (hi : i ∈ xs) : v i = false := by
  have hm : v i ∈ ys.map (fun _ => false) := eq ▸ List.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨_,_,h⟩ := List.mem_map.mp hm
  exact h.symm

private theorem alignZeroWord (seedId : Nat) (ys : List Nat) (hz : [(seedId,false)] ∈ f)
    (h : ∀ x ∈ ys, [(x,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g []) (List.replicate ys.length seedId) ys ∧
      t.cost ≤ 2*ys.length := by
  induction ys generalizing f with
  | nil => exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | cons y ys ih =>
    have hy := h y (List.mem_cons_self ..)
    obtain ⟨g,t,tail,tc⟩ := ih hz (fun x hx => h x (List.mem_cons_of_mem _ hx))
    let f1 := [(seedId,false),(y,true)] :: g
    let f2 := [(seedId,true),(y,false)] :: f1
    let u : Trace g f2 := .weak (t.keep _ hz) (by simp)
      (.weak (List.mem_cons_of_mem _ (t.keep _ hy)) (by simp) .nil)
    have one : GuardedWireEq f2 [] seedId y := .inr (fun z => by cases z <;> simp [f2,f1])
    refine ⟨f2,t.thenDo u,.cons one (tail.mono fun _ _ a => a.keep u),?_⟩
    rw [Trace.costThen]
    have : u.cost = 2 := rfl
    simp only [List.length_cons]
    omega

private theorem rawReplicate (count : Nat) (z : Fin b) :
    (List.replicate count z).map Fin.val = List.replicate count z.val := by simp

/-- Start all three physical lanes at the same zero word, then derive the
    equality with the real shared zero-plus-zero ripple. -/
theorem emitEmptySplit (w : Nat) (zero : Fin base) (hf : Bounded base f)
    (hz : [(zero.val,false)] ∈ f) :
    ∃ k, ∃ start : SplitCount k w, ∃ g, ∃ e : Emission f g,
      k = base+11*w ∧ Bounded k g ∧ start.Witness g zero.val ∧
      (∀ i, (start.side i).raw = List.replicate w zero.val) ∧ e.cost ≤ 90*w+7 := by
  let src : WidthWord base w := ⟨List.replicate w zero,by simp⟩
  let xs := pairWords src src
  let p := buildWord xs zero
  have ksz : p.finish = base+11*w := p.size.trans (pairWordsSize _ _ ▸ rfl)
  have up : base ≤ p.finish := by omega
  let known := fun i : Nat => decide (i ∈ [zero.val])
  have zz : known zero.val = true := by simp [known]
  have fromZero (i : Fin base) (hi : i ∈ src.ids) : known i.val = true := by
    have hz : i = zero := (List.mem_replicate.mp hi).2
    simpa [hz] using zz
  have inputs (ij : Fin base × Fin base) (hi : ij ∈ xs) :
      known ij.1.val = true ∧ known ij.2.val = true :=
    ⟨fromZero _ (List.of_mem_zip hi).1,fromZero _ (List.of_mem_zip hi).2⟩
  have knownOut := (buildWordKnown xs zero known zz inputs).1
  let val : Valuation := fun _ => false
  obtain ⟨g,e,bg,inc,unit,ec⟩ := p.circuit.emitEvaluatedUnits hf val [zero.val]
    (fun i hi => by simpa using (List.mem_singleton.mp hi ▸ zero.isLt : i < base))
    (fun i hi => by have h := List.mem_singleton.mp hi; simpa [h,val] using hz)
    p.sum (fun i hi => (knownOut i hi).2)
  have allFalse : readWord (p.circuit.evaluate val) p.sum = xs.map (fun _ => false) := by
    exact (congrArg Prod.fst (buildWordBits xs zero val)).trans (allFalseRipple xs)
  have pin (i : Nat) (hi : i ∈ p.sum.map Fin.val) : [(i,false)] ∈ g := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have bit := memMapFalse allFalse j hj
    exact bit ▸ unit j hj
  obtain ⟨h,t,eq,tc⟩ := alignZeroWord zero.val (p.sum.map Fin.val) (e.keep _ hz) pin
  obtain ⟨g',tr,bh,cost,keep⟩ := t.keepArena bg
  let tail : Emission g g' := .batch tr .nil
  let pair : WidthWord p.finish w := ⟨p.sum,p.count.trans (pairWordsSize _ _)⟩
  let z := src.up up
  let out : SplitCount p.finish w := ⟨z,z,z,pair,p.carry⟩
  have sl : pair.raw.length = w := by simp [WidthWord.raw,pair.length]
  have zr : z.raw = List.replicate w zero.val := by
    rw [WidthWord.rawUp]
    exact rawReplicate w zero
  have eq' : AlignedWires (GuardedWireEq g' []) out.parent.raw out.pair.raw := by
    change AlignedWires _ z.raw pair.raw
    have repl : List.replicate pair.raw.length zero.val = List.replicate w zero.val := congrArg (fun n => List.replicate n zero.val) sl
    rw [zr,← repl]
    exact reuseAlignedBounded eq keep
      (fun x hx => by have h := (List.mem_replicate.mp hx).2; subst x; omega)
      pair.rawBound
  have real := (realizedWidthAdder src src zero f).mono inc
  have carry : RealizedRipple g' zero.val (z.raw.zip z.raw) pair.raw p.carry.val := by
    simpa only [WidthWord.raw, z,widthWordIdsUp,pair] using real.mono tail.keep
  refine ⟨p.finish,out,g',e.append tail,ksz,bh,⟨carry,eq'⟩,?_,?_⟩
  · intro i
    unfold SplitCount.side
    split <;> first | exact zr | (split <;> exact zr)
  · simp only [tail,Emission.costAppend,Emission.cost,cost]
    change t.cost ≤ 2*pair.raw.length at tc
    rw [sl] at tc
    simp only [List.length_singleton] at ec
    omega


/-- Complete physical three-way accumulation from the common zero pins.
    Requires only local term ripples and equalities, not the result for
    the whole word. The three traces name the original term IDs. -/
theorem emitCountConservation (terms : List (SplitCount base w))
    (zero : Fin base) (hf : Bounded base f) (hz : [(zero.val,false)] ∈ f)
    (known : ∀ a ∈ terms, a.Witness f zero.val) :
    ∃ k, ∃ out : SplitCount k w, ∃ g, ∃ e : Emission f g,
      k = base+11*w+terms.length*(121*w) ∧ Bounded k g ∧ out.Witness g zero.val ∧
      (∀ i, CountRippleFold g base k zero.val (terms.map (fun a => (a.side i).raw))
        (List.replicate w zero.val) (out.side i).raw) ∧
      e.cost ≤ 90*w+7+terms.length*(256+522234460*w) := by
  obtain ⟨m,init,p,first,ms,bp,start,bits,fc⟩ := emitEmptySplit w zero hf hz
  let up : base ≤ m := by omega
  let fresh := terms.map (fun term => term.up up)
  have keep (a : SplitCount m w) (ha : a ∈ fresh) : a.Witness p (wordUp up zero).val := by
    obtain ⟨term,h,rfl⟩ := List.mem_map.mp (show a ∈ terms.map (fun x => x.up up) from ha)
    exact term.retain up first (known term h)
  obtain ⟨k,out,g,fold,ks,bg,done,chain,cost⟩ :=
    emitSplitCountFold fresh init (wordUp up zero) bp (first.keep _ hz) start keep
  have flen : fresh.length = terms.length := List.length_map ..
  rw [flen] at ks cost
  refine ⟨k,out,g,first.append fold,by omega,bg,done,?_,?_⟩
  · intro i
    have old := chain i
    rw [bits i] at old
    simpa [fresh,List.map_map,Function.comp_def] using old.widen up (Nat.le_refl _)
  · rw [Emission.costAppend]
    omega

end HittingXor.ER
