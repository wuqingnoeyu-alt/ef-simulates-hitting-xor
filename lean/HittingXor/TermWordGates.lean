import HittingXor.ProjectionLinks
import HittingXor.CommutativityGates

namespace HittingXor.ER

private theorem sameBits {xs ys : List Bool} (size : xs.length = ys.length)
    (val : Word.value xs = Word.value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at size
    | cons b ys =>
      have h : xs.length = ys.length := by simpa using size
      simp only [Word.value] at val
      cases a <;> cases b <;> simp [digit] at val
      · have e : Word.value xs = Word.value ys := by omega
        exact congrArg (false :: ·) (ih h e)
      · omega
      · omega
      · have e : Word.value xs = Word.value ys := by omega
        exact congrArg (true :: ·) (ih h e)

private theorem zipInside {α β : Type} (x : α × β) (a : List α) (b : List β)
    (h : x ∈ a.zip b) : x.1 ∈ a ∧ x.2 ∈ b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip]
  exact ⟨List.getElem_mem _,List.getElem_mem _⟩

/-- Compile per-bit equalities on a concrete word addition whose data
    inputs have small declared support. The lemma charges the entire
    ripple for every output bit (quadratic width); it never splits on
    the width or on the nonconstant inputs of other adders. -/
theorem emitExactTermSum (a b wanted : WidthWord base width) (zero : Fin base)
    (scope : List (Fin base)) (zeroIn : zero ∈ scope)
    (aIn : ∀ w ∈ a.ids, w ∈ scope) (bIn : ∀ w ∈ b.ids, w ∈ scope)
    (localRows : ∀ v : Valuation,
      (v zero.val = false ∧ (a.value v+b.value v) % 2^width = wanted.value v) ∨
      (∃ d ∈ f, d.length ≤ 3 ∧ ∀ l ∈ d,
        l.1 ∈ scope.map Fin.val ∧ v l.1 = !l.2)) :
    let p := buildWord (pairWords a b) zero
    ∃ g, ∃ t : Trace (p.circuit.output f) g,
      (∀ (i : Fin width), EqIn g
        (p.sum[i.val]'(by rw [p.count,pairWordsSize]; exact i.isLt)).val
        (wanted.ids[i.val]'(by rw [wanted.length]; exact i.isLt)).val) ∧
      t.cost ≤ (2*width)*((77*width+21)*2^scope.length) := by
  dsimp only
  let p := buildWord (pairWords a b) zero
  let ids := scope.map Fin.val
  let out (i : Fin width) : Fin p.finish := p.sum[i.val]'(by rw [p.count,pairWordsSize]; exact i.isLt)
  let expected (i : Fin width) : Fin base := wanted.ids[i.val]'(by rw [wanted.length]; exact i.isLt)
  have bound (i : Nat) (h : i ∈ ids) : i < base := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.isLt
  have deriveBit (i : Fin width) (bit : Bool) :
      ∃ g, ∃ t : Trace (p.circuit.output f) g,
        equalClause (out i).val (expected i).val bit ∈ g ∧
        t.cost ≤ (77*width+21)*2^scope.length := by
    let pin := expected i
    let known := fun j => (j == pin.val) || ids.contains j
    have knownIn (w : Fin base) (h : w ∈ scope) : known w.val = true := by
      have hm : w.val ∈ ids := List.mem_map.mpr ⟨w,h,rfl⟩
      simp [known,hm]
    have live := buildWordKnown (pairWords a b) zero known (knownIn _ zeroIn) (by
      intro x hx
      obtain ⟨l,r⟩ := zipInside x a.ids b.ids hx
      exact ⟨knownIn _ (aIn _ l),knownIn _ (bIn _ r)⟩)
    have io : out i ∈ p.sum := List.getElem_mem _
    obtain ⟨fresh,ready⟩ := live.1 (out i) io
    obtain ⟨g,t,hm,tc⟩ := p.circuit.emitLocalPinned (f := f)
      (c := equalClause (out i).val pin.val bit) (w := 3)
      ids bound pin bit (by simp [equalClause]) (by
        intro v fixed
        rcases localRows v with ⟨z,e⟩ | ⟨d,hd,len,deny⟩
        · apply Or.inl
          have value := (buildWordMod a b zero v z).trans e
          have len1 : (readWord (p.circuit.evaluate v) p.sum).length = width := by
            simp [readWord,p.count]
          have len2 : (readWord v wanted.ids).length = width := by simp [readWord,wanted.length]
          have bits : readWord (p.circuit.evaluate v) p.sum = readWord v wanted.ids :=
            sameBits (len1.trans len2.symm) value
          have same := congrArg (fun bits : List Bool => bits[i.val]?) bits
          have ob : i.val < p.sum.length := by rw [p.count,pairWordsSize]; exact i.isLt
          have pb : i.val < wanted.ids.length := by rw [wanted.length]; exact i.isLt
          have same' : p.circuit.evaluate v (out i).val = v pin.val := by
            simpa [readWord,out,pin,expected,List.getElem?_eq_getElem ob,
              List.getElem?_eq_getElem pb] using same
          have exactBit : p.circuit.evaluate v (out i).val = bit := same'.trans fixed
          exact ⟨_,fresh,ready,by simp [equalClause,exactBit]⟩
        · apply Or.inr
          refine ⟨d,hd,len,?_⟩
          intro l hl
          obtain ⟨hs,eq⟩ := deny l hl
          have smaller := bound l.1 hs
          rw [p.circuit.availableBelow _ smaller,p.circuit.evaluateBelow _ smaller]
          refine ⟨?_,eq⟩
          have hin : l.1 ∈ ids := hs
          simp [known,hin])
    have delta : p.finish-base = 11*width := by
      have ep : p.finish = base+11*width := by simpa only [pairWordsSize] using p.size
      omega
    rw [delta,← Nat.mul_assoc,List.length_map] at tc
    change t.cost+2 ≤ (77*width+21)*2^scope.length at tc
    exact ⟨g,t,hm,by omega⟩
  let target := (List.ofFn (fun i : Fin width => i)).flatMap (fun i =>
    [equalClause (out i).val (expected i).val false,equalClause (out i).val (expected i).val true])
  obtain ⟨g,t,hm,tc⟩ := deriveBatch (p.circuit.output f) target ((77*width+21)*2^scope.length) (by
    intro c hc
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact deriveBit i false
    · exact deriveBit i true)
  have targetLength : target.length = 2*width := by
    have sz (xs : List (Fin width)) :
        (xs.flatMap (fun i =>
          [equalClause (out i).val (expected i).val false,equalClause (out i).val (expected i).val true])).length =
            2*xs.length := by
      induction xs <;> simp_all [List.flatMap_cons] <;> omega
    simp [target,sz]
  refine ⟨g,t,?_,by rwa [targetLength] at tc⟩
  intro i bit
  change equalClause (out i).val (expected i).val bit ∈ g
  apply hm
  apply List.mem_flatMap.mpr
  have mem : i ∈ List.ofFn (fun j : Fin width => j) :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp [i.isLt],by simp⟩
  exact ⟨i,mem,by cases bit <;> simp⟩

private theorem hitWordIds (width shift : Nat) (zero hit : Fin base) (i : Fin base)
    (h : i ∈ (hitWord width shift zero hit).ids) : i = zero ∨ i = hit := by
  change i ∈ (List.replicate shift zero ++ [hit] ++ List.replicate width zero).take width at h
  have h := List.mem_of_mem_take h
  simp only [List.mem_append,List.mem_singleton] at h
  rcases h with (h | h) | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr h
  · exact Or.inl (List.eq_of_mem_replicate h)

private theorem widthValueBound (p : WidthWord n width) (v : Valuation) : p.value v < 2^width := by
  have h := Word.valueBound (readWord v p.ids)
  simpa [WidthWord.value,readWord,p.length] using h

/-- The pivoted active bit occurs at the same position in all three
    actual term words. Arithmetic correctness and all per-bit clauses
    are emitted from the four-wire support, with no semantic shortcut. -/
theorem emitPivotWeightedTerm (width shift : Nat) (hs : shift < width)
    (zero parent left right : Fin base) (c0 : [(zero.val,false)] ∈ f)
    (lp : [(left.val,false),(parent.val,true)] ∈ f)
    (rp : [(right.val,false),(parent.val,true)] ∈ f)
    (apart : [(left.val,false),(right.val,false)] ∈ f)
    (union : [(parent.val,false),(left.val,true),(right.val,true)] ∈ f) :
    let word := hitWord width shift zero
    let p := buildWord (pairWords (word left) (word right)) zero
    ∃ g, ∃ t : Trace (p.circuit.output f) g,
      (∀ i : Fin width, EqIn g
        (p.sum[i.val]'(by rw [p.count,pairWordsSize]; exact i.isLt)).val
        ((word parent).ids[i.val]'(by rw [(word parent).length]; exact i.isLt)).val) ∧
      t.cost ≤ (2*width)*((77*width+21)*16) := by
  dsimp only
  let word := hitWord width shift zero
  let scope := [zero,parent,left,right]
  have incl (j : Fin base) (hj : j ∈ scope) (x : Fin base) (h : x ∈ (word j).ids) : x ∈ scope := by
    rcases hitWordIds width shift zero j x h with rfl | rfl
    · simp [scope]
    · exact hj
  apply emitExactTermSum (word left) (word right) (word parent) zero scope
    (by simp [scope]) (incl left (by simp [scope])) (incl right (by simp [scope]))
  intro v
  let ids := scope.map Fin.val
  have unsupported {d : Clause} (hd : d ∈ f) (size : d.length ≤ 3)
      (lhs : ∀ l ∈ d, l.1 ∈ ids) (rhs : ∀ l ∈ d, v l.1 = !l.2) :
      ∃ d ∈ f, d.length ≤ 3 ∧ ∀ l ∈ d, l.1 ∈ ids ∧ v l.1 = !l.2 :=
    ⟨d,hd,size,fun l hl => ⟨lhs l hl,rhs l hl⟩⟩
  have close (p l r : Bool) (z : v zero.val = false)
      (pp : v parent.val = p) (ll : v left.val = l) (rr : v right.val = r)
      (good : digit l + digit r = digit p) :
      (v zero.val = false ∧ ((word left).value v + (word right).value v) % 2^width =
        (word parent).value v) ∨
        (∃ d ∈ f, d.length ≤ 3 ∧ ∀ q ∈ d, q.1 ∈ ids ∧ v q.1 = !q.2) := by
    left
    refine ⟨z,?_⟩
    have equality : (word left).value v+(word right).value v = (word parent).value v := by
      change Word.value (readWord v (weightedWord width shift zero left)) +
        Word.value (readWord v (weightedWord width shift zero right)) =
        Word.value (readWord v (weightedWord width shift zero parent))
      rw [weightedWordValue _ _ _ _ _ z hs,weightedWordValue _ _ _ _ _ z hs,
        weightedWordValue _ _ _ _ _ z hs,pp,ll,rr,← Nat.mul_add,good]
    rw [equality,Nat.mod_eq_of_lt (widthValueBound _ _)]
  by_cases z : v zero.val = false
  · cases p : v parent.val <;> cases l : v left.val <;> cases r : v right.val
    all_goals first
    | exact close _ _ _ z p l r (by decide)
    | apply Or.inr
      apply unsupported apart (by simp)
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl <;> simp [ids,scope]
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl
        · exact l
        · exact r
    | apply Or.inr
      apply unsupported lp (by simp)
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl <;> simp [ids,scope]
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl
        · exact l
        · exact p
    | apply Or.inr
      apply unsupported rp (by simp)
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl <;> simp [ids,scope]
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl
        · exact r
        · exact p
    | apply Or.inr
      apply unsupported union (by simp)
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp [ids,scope]
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact p
        · exact l
        · exact r
  · apply Or.inr
    apply unsupported c0 (by simp)
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simp [ids,scope]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      cases e : v zero.val <;> simp_all

/-- A nonpivot term doubles a shared hit, which is exactly a one-bit
    shift on the same hit ID and the same zero source. -/
theorem emitDoubledWeightedTerm (width shift : Nat) (hs : shift+1 < width)
    (zero hit : Fin base) (c0 : [(zero.val,false)] ∈ f) :
    let input := hitWord width shift zero hit
    let target := hitWord width (shift+1) zero hit
    let p := buildWord (pairWords input input) zero
    ∃ g, ∃ t : Trace (p.circuit.output f) g,
      (∀ i : Fin width, EqIn g
        (p.sum[i.val]'(by rw [p.count,pairWordsSize]; exact i.isLt)).val
        (target.ids[i.val]'(by rw [target.length]; exact i.isLt)).val) ∧
      t.cost ≤ (2*width)*((77*width+21)*4) := by
  dsimp only
  let input := hitWord width shift zero hit
  let target := hitWord width (shift+1) zero hit
  let scope := [zero,hit]
  have incl (j : Nat) (x : Fin base) (h : x ∈ (hitWord width j zero hit).ids) : x ∈ scope := by
    rcases hitWordIds width j zero hit x h with rfl | rfl <;> simp [scope]
  apply emitExactTermSum input input target zero scope (by simp [scope]) (incl _) (incl _)
  intro v
  by_cases z : v zero.val = false
  · left
    refine ⟨z,?_⟩
    have h : input.value v + input.value v = target.value v := by
      change Word.value (readWord v (weightedWord width shift zero hit)) +
        Word.value (readWord v (weightedWord width shift zero hit)) =
        Word.value (readWord v (weightedWord width (shift+1) zero hit))
      rw [weightedWordValue _ _ _ _ _ z (by omega),weightedWordValue _ _ _ _ _ z hs,
        Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
    rw [h,Nat.mod_eq_of_lt (widthValueBound target v)]
  · right
    refine ⟨_,c0,by simp,fun l hl => ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨by simp [scope],by cases e : v zero.val <;> simp_all⟩

/-- Indexed pivot of a real affine boundary. The original source rows
    generate both child hits, the common parent, and the clausal equality
    of the actual child-term sum with its parent word. -/
theorem emitPivotBoundaryTerm (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (truthUnit : [(truth.val,true)] ∈ f) (zeroUnit : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (width shift : Nat) (weightFits : shift < width) :
    let k := rs.length
    let r := 3*k
    let jobs := 2*k+1
    ∃ mid, ∃ m, ∃ p : Circuit base mid, ∃ q : Circuit mid m,
      ∃ hits : Wiring 3 mid, ∃ z : Fin mid, ∃ sum : WidthWord m width,
      ∃ out, ∃ e : Emission f out,
        Bounded m out ∧ m ≤ base+ws.length*(5*r)+r+11*width ∧
        e.cost ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+
          3*(k*(k+1))+110*k+28+11*width+(2*width)*((77*width+21)*16) ∧
        (∀ v, v truth.val = true → v zero.val = false →
          p.evaluate v (hits 0).val = Affine.holds (rs.map (Affine.eliminate rs[pivot.val])) (ws.map v) ∧
          ∀ b : Bool, p.evaluate v (hits (branchTag b)).val = Affine.holds rs (b :: ws.map v)) ∧
        (∀ c ∈ p.output [], c ∈ out) ∧
        RowMask out base mid ws (rs.map (Affine.eliminate rs[pivot.val])) truth.val zero.val (hits 0).val ∧
        (∀ b : Bool, RowMask out base mid ws (rs.map (fun e => Affine.restrict e b))
          truth.val zero.val (hits (branchTag b)).val) ∧
        (let expected := hitWord width shift z (hits 0)
         let add := buildWord (pairWords (hitWord width shift z (hits 1)) (hitWord width shift z (hits 2))) z
         (∀ c ∈ add.circuit.output [], c ∈ out) ∧
         ∃ he : add.finish = m, (he ▸ add.circuit : Circuit mid m) = q ∧
           (he ▸ add.sum : List (Fin m)) = sum.ids ∧ z.val = zero.val ∧
           (∀ i : Fin width, EqIn out
             (sum.ids[i.val]'(by rw [sum.length]; exact i.isLt)).val
             (expected.ids[i.val]'(by rw [expected.length]; exact i.isLt)).val)) := by
  dsimp only
  let k := rs.length
  let r := 3*k
  let jobs := 2*k+1
  obtain ⟨mid,p,hits,sel,g,e,sz,bg,ec,maskDefs,lo,hi,apart,union,sem,parentMask,childMasks⟩ :=
    emitPivotPairStage ws rs pivot pHead truth zero truthUnit zeroUnit small hf
  have grow : base ≤ mid := by
    have cost := p.emitCost hf
    omega
  let z := wordUp grow zero
  have hz : [(z.val,false)] ∈ g := e.keep _ zeroUnit
  let a := hitWord width shift z (hits 1)
  let b := hitWord width shift z (hits 2)
  let expected := hitWord width shift z (hits 0)
  let q := buildWord (pairWords a b) z
  have qs : q.finish = mid+11*width := by simpa only [pairWordsSize] using q.size
  have word := emitPivotWeightedTerm (f := g) width shift weightFits z (hits 0) (hits 1) (hits 2) hz
    (lo _ (by simp [ext])) (hi _ (by simp [ext])) apart union
  obtain ⟨h,t,eqs,tc⟩ := word
  obtain ⟨out,tr,arena,price,keep⟩ := t.keepArena (q.circuit.outputBound bg)
  let sum : WidthWord q.finish width := ⟨q.sum,q.count.trans (pairWordsSize _ _)⟩
  let after : Emission (q.circuit.output g) out := .batch tr .nil
  let total := e.append ((q.circuit.emit bg).append after)
  refine ⟨mid,q.finish,p,q.circuit,hits,z,sum,out,total,arena,?_,?_,
    (fun v h1 h0 => ⟨(sem v h1 h0).1,(sem v h1 h0).2.1⟩),?_,?_,?_,?_⟩
  · change mid ≤ base+ws.length*(5*r)+r at sz
    change _ ≤ base+ws.length*(5*r)+r+11*width
    omega
  · have qc := q.circuit.emitCost bg
    have qc' : (q.circuit.emit bg).cost+mid = q.finish := qc
    change e.cost ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+
      3*(k*(k+1))+110*k+28 at ec
    simp only [total,after,Emission.costAppend,Emission.cost,price]
    change _ ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+
      3*(k*(k+1))+110*k+28+11*width+(2*width)*((77*width+21)*16)
    omega
  · exact fun c hc => after.keep _ (q.circuit.keep _ _ (maskDefs c hc))
  · exact parentMask.transport (fun c hc => after.keep _ (q.circuit.keep _ _ hc)) (Nat.le_refl _) (Nat.le_refl _)
  · intro bb
    exact (childMasks bb).transport (fun c hc => after.keep _ (q.circuit.keep _ _ hc)) (Nat.le_refl _) (Nat.le_refl _)
  · refine ⟨fun c hc => after.keep _ (q.circuit.outputMonotone (fun _ h => by simp at h) c hc),rfl,rfl,rfl,rfl,?_⟩
    intro i bit
    apply keep _ (eqs i bit)
    intro l hl
    simp only [equalClause,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Fin.isLt _
    · exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)

/-- The no-pivot boundary keeps the same physical hit for both children
    and the parent. The exact count layout shifts that hit one bit. -/
theorem emitUnpivotedBoundaryTerm (ws : List Nat) (s : Affine.Summary)
    (noPivot : Affine.pivot s.rows = none) (truth zero : Fin base)
    (zeroUnit : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (width : Nat) (fits : s.free+1 < width) :
    let cap := rectangleCap [(Affine.advance s).rows]
    ∃ mid, ∃ p : Circuit base mid, ∃ hit z : Fin mid,
      let input := hitWord width s.free z hit
      let target := hitWord width (Affine.advance s).free z hit
      let q := buildWord (pairWords input input) z
      ∃ g, ∃ e : Emission f g,
        Bounded q.finish g ∧ q.finish ≤ base+ws.length*(5*cap)+cap+11*width ∧
        (∀ c ∈ p.output [], c ∈ g) ∧ z.val = zero.val ∧
        e.cost ≤ ws.length*(5*cap)+cap+cap*(cap+1)+11*width+(2*width)*((77*width+21)*4) ∧
        (∀ v, v truth.val = true → v zero.val = false →
          p.evaluate v hit.val = Affine.holds (Affine.advance s).rows (ws.map v) ∧
          ∀ b : Bool, p.evaluate v hit.val = Affine.holds s.rows (b::ws.map v)) ∧
        RowMask g base mid ws (Affine.advance s).rows truth.val zero.val hit.val ∧
        (∀ b : Bool, RowMask g base mid ws (s.rows.map (fun e => Affine.restrict e b))
          truth.val zero.val hit.val) ∧
        (∀ c ∈ q.circuit.output [], c ∈ g) ∧
        (∀ i : Fin width, EqIn g
          (q.sum[i.val]'(by rw [q.count,pairWordsSize]; exact i.isLt)).val
          (target.ids[i.val]'(by rw [target.length]; exact i.isLt)).val) := by
  dsimp only
  let cap := rectangleCap [(Affine.advance s).rows]
  obtain ⟨mid,p,hit,g,e,bg,midSize,maskDefs,cost,shift,sem,parentMask,childMasks⟩ := emitNoPivotMask ws s noPivot truth zero small hf
  have start := p.emitCost hf
  have grow : base ≤ mid := by omega
  let z := wordUp grow zero
  let input := hitWord width s.free z hit
  let q := buildWord (pairWords input input) z
  have hz : [(z.val,false)] ∈ g := e.keep _ zeroUnit
  obtain ⟨h,t,eqs,tc⟩ := emitDoubledWeightedTerm (f := g) width s.free fits z hit hz
  obtain ⟨out,tr,arena,price,keep⟩ := t.keepArena (q.circuit.outputBound bg)
  let after : Emission (q.circuit.output g) out := .batch tr .nil
  let total := e.append ((q.circuit.emit bg).append after)
  have qs : q.finish = mid+11*width := by simpa only [pairWordsSize] using q.size
  refine ⟨mid,p,hit,z,out,total,arena,?_,
    fun c hc => after.keep _ (q.circuit.keep _ _ (maskDefs c hc)),rfl,?_,sem,?_,?_,?_,?_⟩
  · change q.finish ≤ base+ws.length*(5*cap)+cap+11*width
    change mid ≤ base+ws.length*(5*cap)+cap at midSize
    omega
  · have qc := q.circuit.emitCost bg
    have qs : q.finish = mid+11*width := by simpa only [pairWordsSize] using q.size
    change (q.circuit.emit bg).cost+mid = q.finish at qc
    simp only [total,after,Emission.costAppend,Emission.cost,price]
    change e.cost ≤ ws.length*(5*cap)+cap+cap*(cap+1) at cost
    change _ ≤ ws.length*(5*cap)+cap+cap*(cap+1)+11*width+(2*width)*((77*width+21)*4)
    omega
  · exact parentMask.transport (fun c hc => after.keep _ (q.circuit.keep _ _ hc)) (Nat.le_refl _) (Nat.le_refl _)
  · intro bb
    exact (childMasks bb).transport (fun c hc => after.keep _ (q.circuit.keep _ _ hc)) (Nat.le_refl _) (Nat.le_refl _)
  · intro c hc
    exact after.keep _ (q.circuit.outputMonotone (fun _ h => by simp at h) _ hc)
  · intro i bit
    rw [shift]
    apply keep _ (eqs i bit)
    intro l hl
    simp only [equalClause,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Fin.isLt _
    · exact Nat.lt_of_lt_of_le (Fin.isLt _) (by
        have es : q.finish = mid+11*(pairWords input input).length := q.size
        omega)

end HittingXor.ER
