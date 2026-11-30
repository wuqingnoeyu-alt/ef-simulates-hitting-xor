import HittingXor.DisjointSubconflict

namespace HittingXor.ER

private theorem prefixHead (row : Fin (r+1) → Bool) (k : Nat) (bound : k ≤ r) :
    prefixParity row (k+1) = xor (row 0) (prefixParity (fun i : Fin r => row i.succ) k) := by
  induction k with
  | zero => simp [prefixParity,show 0 < r+1 by omega]
  | succ k ih =>
    have hk : k+1 < r+1 := by omega
    have hl : k < r := by omega
    have next {n : Nat} (state : Fin n → Bool) (j : Nat) (h : j < n) :
        prefixParity state (j+1) = xor (prefixParity state j) (state ⟨j,h⟩) := by
      rw [prefixParity,dif_pos h]
    rw [next row (k+1) hk,next _ k hl,ih (by omega)]
    change xor (xor (row 0) (prefixParity (fun i : Fin r => row i.succ) k))
        (row ⟨k+1,hk⟩) = xor (row 0)
          (xor (prefixParity (fun i : Fin r => row i.succ) k) (row ⟨k+1,hk⟩))
    generalize row 0 = a
    generalize row ⟨k+1,hk⟩ = b
    generalize prefixParity (fun i : Fin r => row i.succ) k = c
    cases a <;> cases b <;> cases c <;> rfl

/-- Keep every source row lane even for a zero selector. The zero
    selector contributes the prefix-zero lane, not an omitted row wire. -/
theorem prefixMasked (rs : Affine.System) (picks : List Bool)
    (length : picks.length = rs.length)
    (value : Affine.Equation → Bool)
    (empty : value ⟨[],false⟩ = false)
    (sum : ∀ a b, value (Affine.addEquations a b) = xor (value a) (value b)) :
    prefixParity (fun i : Fin rs.length => picks[i.val]?.getD false && value rs[i.val]) rs.length =
      value (Affine.combineRows rs picks) := by
  induction rs generalizing picks with
  | nil => cases picks <;> simpa [prefixParity,Affine.combineRows] using empty.symm
  | cons e es ih =>
    cases picks with
    | nil => simp at length
    | cons b bs =>
      have len : bs.length = es.length := by simpa using length
      let fn : Fin (es.length+1) → Bool := fun i =>
        (b::bs)[i.val]?.getD false && value ((e::es)[i.val])
      change prefixParity fn (es.length+1) = _
      rw [prefixHead fn es.length (Nat.le_refl _)]
      dsimp only [fn]
      have he : (fun i : Fin es.length => (b::bs)[i.succ.val]?.getD false &&
          value ((e::es)[i.succ.val])) =
          (fun i : Fin es.length => bs[i.val]?.getD false && value es[i.val]) := by
        funext i
        simp [Fin.val_succ]
      rw [he,ih bs len]
      cases b with
      | false => simp [Affine.combineRows]
      | true => simp [Affine.combineRows,sum]

private def wider (le : n ≤ m) (wire : Fin n) : Fin m :=
  ⟨wire.val,Nat.lt_of_lt_of_le wire.isLt le⟩

/-- The two actual, independently readable membership gates, built from
    the existing row wires, plus their guarded projections. -/
theorem emitTwoHits (a b : List (Fin n)) (truth : Fin n) :
    ∃ m, ∃ p : Circuit n m, ∃ hitA hitB : Fin m,
      m = n+a.length+b.length ∧
      (∀ v, p.evaluate v hitA.val = (v truth.val && a.all (fun l => !v l.val)) ∧
        p.evaluate v hitB.val = (v truth.val && b.all (fun l => !v l.val))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ l, l ∈ a ∨ l ∈ b → (l.val,false)::[(hitA.val,false),(hitB.val,false)] ∈ g) ∧
        t.cost ≤ a.length*(a.length+2)+b.length*(b.length+2) := by
  obtain ⟨mid,p,hitA,sz,ev,g,t,left,tc⟩ := emitRowAnd (f := f) a truth
  have le : n ≤ mid := by omega
  let bs := b.map (wider le)
  obtain ⟨m,q,hitB,sz',ev',h,u,right,uc⟩ := emitRowAnd (f := g) bs (wider le truth)
  have szB : bs.length = b.length := by simp [bs]
  let oldA := wider (show mid ≤ m by omega) hitA
  let guard : Clause := [(oldA.val,false),(hitB.val,false)]
  let projections : List Clause := (a++b).map (fun l => (l.val,false)::guard)
  have clause (c : Clause) (hc : c ∈ projections) :
      ∃ g', ∃ t' : Trace h g', c ∈ g' ∧ t'.cost ≤ 1 := by
    obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hc
    have one : [(oldA.val,false),(l.val,false)] ∈ h ∨ [(hitB.val,false),(l.val,false)] ∈ h := by
      rcases List.mem_append.mp hm with hA | hB
      · exact Or.inl (u.keep _ (q.keep _ _ (left l hA)))
      · exact Or.inr (right (wider le l) (List.mem_map.mpr ⟨l,hB,rfl⟩))
    let c : Clause := (l.val,false)::guard
    have weaken (w : Nat) (hw : (w,false) ∈ guard) (hin : [(w,false),(l.val,false)] ∈ h) :
        ∃ g', ∃ t' : Trace h g', c ∈ g' ∧ t'.cost ≤ 1 := by
      have sub : ∀ x ∈ [(w,false),(l.val,false)], x ∈ c := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_cons_of_mem _ hw
        · exact List.mem_cons_self ..
      let tr : Trace h (c::h) := .weak (b := c) hin sub .nil
      exact ⟨c::h,tr,List.mem_cons_self ..,Nat.le_refl 1⟩
    rcases one with ha | hb
    · exact weaken _ (by simp [guard]) ha
    · exact weaken _ (by simp [guard]) hb
  obtain ⟨out,v,all,vc⟩ := deriveBatch h projections 1 clause
  let defs := q.output (p.output f)
  let seq := p.thenDo q
  have eq : seq.output f = defs := p.outputThen q f
  obtain ⟨stem,s,inc,sc⟩ := t.rebase defs (q.keep _)
  obtain ⟨last,z,keep,zc⟩ := (u.thenDo v).rebase stem (q.outputSub _ _ _ s.keep inc)
  refine ⟨m,seq,oldA,hitB,by omega,?_,last,eq.symm ▸ s.thenDo z,?_,?_⟩
  · intro v
    rw [show seq.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v]
    constructor
    · change q.evaluate (p.evaluate v) hitA.val = _
      rw [q.evaluateBelow _ hitA.isLt,ev]
    · rw [ev']
      change (p.evaluate v truth.val && (b.map (wider le)).all
        (fun l => !p.evaluate v l.val)) = _
      rw [p.evaluateBelow _ truth.isLt,List.all_map]
      have he : ((fun l : Fin mid => !p.evaluate v l.val) ∘ wider le) =
          (fun l : Fin n => !v l.val) := by
        funext l
        change (!(p.evaluate v l.val)) = (!v l.val)
        rw [p.evaluateBelow _ l.isLt]
      rw [he]
  · intro l hm
    exact keep _ (all _ (List.mem_map.mpr ⟨l,List.mem_append.mpr hm,rfl⟩))
  · have same : (eq.symm ▸ s.thenDo z : Trace (seq.output f) last).cost = (s.thenDo z).cost := by
      generalize s.thenDo z = tr
      generalize seq.output f = other at eq ⊢
      subst other
      rfl
    rw [same,Trace.costThen,sc,zc,Trace.costThen]
    rw [szB] at uc
    have vbound : v.cost ≤ a.length+b.length := by simpa [projections] using vc
    simp only [Nat.mul_add,Nat.mul_one] at tc uc ⊢
    omega

/-- An arbitrary shared guard accompanies the selected accumulation.
    A skipped row uses the known-zero lane even when that row's own
    equation is false, so selection never alters either flat gate. -/
theorem propagateSelectedZero (guards : Clause) (w : Wiring (2*r+1) n) (choose : Fin r → Bool)
    (start : [((w (prefixLane r 0 (Nat.zero_le _))).val,false)] ∈ f)
    (terms : ∀ i : Fin r, choose i = true → ((w (termLane i)).val,false)::guards ∈ f)
    (steps : ∀ i : Fin r,
      [((w (prefixLane r (i.val+1) i.isLt)).val,false),
       ((w (prefixLane r i.val (Nat.le_of_lt i.isLt))).val,true),((w (pickedTerm choose i)).val,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, ((w (prefixLane r r (Nat.le_refl _))).val,false)::guards ∈ g ∧
      t.cost ≤ r*(6*guards.length+12)+1 := by
  let c : Clause := ((w (prefixLane r 0 (Nat.zero_le _))).val,false)::guards
  let init : Trace f (c::f) := .weak (b := c) start (by intro l h; simp_all [c]) .nil
  have derive (i : Nat) (hi : i ≤ r) :
      ∃ g, ∃ t : Trace (c::f) g, ((w (prefixLane r i hi)).val,false)::guards ∈ g ∧
        t.cost ≤ i*(6*guards.length+12) := by
    induction i with
    | zero => exact ⟨_,.nil,List.mem_cons_self ..,by simp [Trace.cost]⟩
    | succ i ih =>
      have lt : i < r := hi
      let j : Fin r := ⟨i,lt⟩
      obtain ⟨g,t,prev,tc⟩ := ih (Nat.le_of_lt lt)
      have term : ((w (pickedTerm choose j)).val,false)::guards ∈ g := by
        cases h : choose j with
        | false => simpa [pickedTerm,h] using t.keep _ (List.mem_cons_self c f)
        | true => simpa [pickedTerm,h] using t.keep _ (init.keep _ (terms j h))
      obtain ⟨out,u,current,uc⟩ := guardedXorZero guards
        (w (prefixLane r i (Nat.le_of_lt lt))).val (w (pickedTerm choose j)).val
        (w (prefixLane r (i+1) hi)).val prev term (t.keep _ (init.keep _ (steps j)))
      refine ⟨out,t.thenDo u,current,?_⟩
      rw [Trace.costThen,Nat.add_mul]
      omega
  obtain ⟨g,t,last,tc⟩ := derive r (Nat.le_refl _)
  refine ⟨g,init.thenDo t,last,?_⟩
  rw [Trace.costThen]
  change 1+t.cost ≤ _
  omega

private theorem evalListRows (w : Fin r → Fin n) (idx : Fin k → Fin r)
    (rho : Valuation) (rs : List Affine.Equation) (x : List Bool)
    (size : rs.length = k)
    (sem : ∀ i : Fin k, rho (w (idx i)).val = Affine.deficit
      (rs.get ⟨i.val,by rw [size]; exact i.isLt⟩) x) :
    (List.ofFn (fun i : Fin k => w (idx i))).all (fun l => !rho l.val) =
      Affine.holds rs x := by
  subst k
  apply Bool.eq_iff_iff.mpr
  unfold Affine.holds
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have hm : w (idx ⟨i,hi⟩) ∈ List.ofFn (fun j => w (idx j)) :=
      List.mem_iff_getElem.mpr ⟨i,by simp [hi],by rw [List.getElem_ofFn]⟩
    simpa [sem,Affine.ok,List.get_eq_getElem] using h _ hm
  · intro h l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
    rw [List.getElem_ofFn,sem]
    exact h _ (List.getElem_mem (by simpa using hi))

/-- Derive the binary exclusion clause on gates for the two complete
    original flats. Selector bits are found by Lean's affine witness
    theorem and never added as input annotations or clauses. -/
theorem emitFlatConflict (ws : List Nat) (a b : Affine.System)
    (apart : Affine.Apart ws.length a b) (bounded : ∀ j ∈ ws, j < n) (lo hi : Fin n)
    (zeroBit : [(lo.val,false)] ∈ f) (oneBit : [(hi.val,true)] ∈ f) :
    let r := a.length+b.length
    ∃ m, ∃ p : Circuit n m, ∃ hitA hitB : Fin m,
      m = n+ws.length*(5*(2*r+1))+r ∧
      (∀ v, v lo.val = false → v hi.val = true →
        p.evaluate v hitA.val = Affine.holds a (ws.map v) ∧
        p.evaluate v hitB.val = Affine.holds b (ws.map v)) ∧
      ∃ g, ∃ t : Trace (p.output f) g, [(hitA.val,false),(hitB.val,false)] ∈ g ∧
        t.cost ≤ 8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21)))+
          a.length*(a.length+2)+b.length*(b.length+2)+24*r+2 := by
  dsimp only
  let source := a++b
  let r := a.length+b.length
  have len : source.length = r := by simp [source,r]
  obtain ⟨picks,plen,pos,neg⟩ := Affine.normalizedDisjointWitness ws.length a b apart
  let rows : Fin r → Affine.Equation := fun i => source[i.val]'(by rw [len]; exact i.isLt)
  let choose : Fin r → Bool := fun i => picks[i.val]?.getD false
  have norm (k : Nat) (lk : source.length = k) (value : Affine.Equation → Bool)
      (empty : value ⟨[],false⟩ = false)
      (sum : ∀ a b, value (Affine.addEquations a b) = xor (value a) (value b)) :
      prefixParity (fun i : Fin k => picks[i.val]?.getD false &&
        value (source.get ⟨i.val,by rw [lk]; exact i.isLt⟩)) k =
        value (Affine.combineRows source picks) := by
    subst k
    simpa [List.get_eq_getElem] using prefixMasked source picks (plen.trans len.symm) value empty sum
  have one : prefixParity (fun i => choose i && (rows i).rhs) r = true := by
    have e := norm r len (fun e => e.rhs) rfl (fun x y => by
      change Affine.bx x.rhs y.rhs = xor x.rhs y.rhs
      cases x.rhs <;> cases y.rhs <;> rfl)
    exact e.trans pos
  have zero (j : Fin ws.length) :
      prefixParity (fun i => choose i && (rows i).bits[j.val]?.getD false) r = false := by
    have e := norm r len (fun e => e.bits[j.val]?.getD false)
      (by cases j.val <;> rfl) (fun x y => bitAdd x.bits y.bits j.val)
    exact e.trans (getDefaultZero _ _ _ j.isLt neg)
  let bits := chainBits choose (fun i => (rows i).rhs)
  let seed : Wiring (2*r+1) n := fun i => if bits i then hi else lo
  have unit (i : Fin (2*r+1)) : [((seed i).val,bits i)] ∈ f := by
    unfold seed
    cases e : bits i with
    | false => simpa [e] using zeroBit
    | true => simpa [e] using oneBit
  obtain ⟨mid,p,last,sz,ev,g,t,first,lastUnit,step,tc⟩ :=
    emitSelectedParity ws rows choose true bounded seed unit one zero
  let ia : Fin a.length → Fin r := fun i => ⟨i.val,by have := i.isLt; dsimp [r]; omega⟩
  let ib : Fin b.length → Fin r := fun i => ⟨a.length+i.val,by have := i.isLt; dsimp [r]; omega⟩
  let wa := List.ofFn (fun i => last (termLane (ia i)))
  let wb := List.ofFn (fun i => last (termLane (ib i)))
  let root := wider (show n ≤ mid by omega) hi
  obtain ⟨m,q,hitA,hitB,sz',ev',h,u,proj,uc⟩ := emitTwoHits (f := g) wa wb root
  have waLen : wa.length = a.length := by simp [wa]
  have wbLen : wb.length = b.length := by simp [wb]
  have le : mid ≤ m := by omega
  let w : Wiring (2*r+1) m := fun i => wider le (last i)
  let guards : Clause := [(hitA.val,false),(hitB.val,false)]
  have preserve (c : Clause) (hc : c ∈ g) : c ∈ h := u.keep _ (q.keep _ _ hc)
  have projection (i : Fin r) : ((w (termLane i)).val,false)::guards ∈ h := by
    change ((last (termLane i)).val,false)::guards ∈ h
    apply proj
    by_cases h : i.val < a.length
    · left
      apply List.mem_iff_getElem.mpr
      refine ⟨i.val,by rwa [waLen],?_⟩
      unfold wa
      rw [List.getElem_ofFn]
    · right
      have hh : i.val-a.length < b.length := by
        have := i.isLt
        dsimp [r] at this
        omega
      apply List.mem_iff_getElem.mpr
      refine ⟨i.val-a.length,by rwa [wbLen],?_⟩
      unfold wb
      rw [List.getElem_ofFn]
      have eq : ib ⟨i.val-a.length,hh⟩ = i := by
        apply Fin.ext
        change a.length+(i.val-a.length) = i.val
        omega
      rw [eq]
  obtain ⟨endF,z,lastZero,zc⟩ := propagateSelectedZero guards w choose
    (preserve _ first) (fun i _ => projection i) (fun i => preserve _ (step i))
  let final : Trace endF (guards::endF) := .res (s := true) (z.keep _ (preserve _ lastUnit)) lastZero .nil
  let all := p.thenDo q
  let defs := q.output (p.output f)
  have eq : all.output f = defs := p.outputThen q f
  obtain ⟨stem,s,inc,sc⟩ := t.rebase defs (q.keep _)
  obtain ⟨out,y,inc',yc⟩ := (u.thenDo (z.thenDo final)).rebase stem (q.outputSub _ _ _ s.keep inc)
  refine ⟨m,all,hitA,hitB,?_,?_,out,eq.symm ▸ s.thenDo y,
    inc' _ (List.mem_cons_self ..),?_⟩
  · change m = n+ws.length*(5*(2*r+1))+r
    omega
  · intro v vl vh
    rw [show all.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v]
    obtain ⟨ha,hb⟩ := ev' (p.evaluate v)
    change q.evaluate (p.evaluate v) hitA.val = _ ∧ q.evaluate (p.evaluate v) hitB.val = _
    rw [ha,hb]
    have trueEval : p.evaluate v root.val = true := by
      change p.evaluate v hi.val = true
      rw [p.evaluateBelow _ hi.isLt,vh]
    rw [trueEval,Bool.true_and,Bool.true_and]
    have termEval (i : Fin r) :
        p.evaluate v (last (termLane i)).val = Affine.deficit (rows i) (ws.map v) := by
      rw [ev,witnessTermScan]
      have hr : v (seed (termLane i)).val = (rows i).rhs := by
        have he : bits (termLane i) = (rows i).rhs := chainBitsTerm _ _ i
        simp only [seed,he]
        cases hh : (rows i).rhs with
        | false => simpa [hh] using vl
        | true => simpa [hh] using vh
      rw [hr]
      unfold Affine.deficit Affine.bx
      generalize (rows i).rhs = b
      generalize Affine.dot (rows i).bits (ws.map v) = a
      cases a <;> cases b <;> rfl
    constructor
    · apply evalListRows (fun i => last (termLane i)) ia (p.evaluate v) a (ws.map v) rfl
      intro i
      rw [termEval]
      congr 1
      exact List.getElem_append_left (as := a) (bs := b) i.isLt
    · apply evalListRows (fun i => last (termLane i)) ib (p.evaluate v) b (ws.map v) rfl
      intro i
      rw [termEval]
      congr 1
      rw [show rows (ib i) = (a++b)[a.length+i.val]'(by simp) from rfl,
        List.getElem_append_right (by omega)]
      have ji : a.length + i.val - a.length = i.val := by omega
      simp only [ji,List.get_eq_getElem]
  · have same : (eq.symm ▸ s.thenDo y : Trace (all.output f) out).cost = (s.thenDo y).cost := by
      generalize s.thenDo y = tr
      generalize all.output f = other at eq ⊢
      subst other
      rfl
    rw [same,Trace.costThen,sc,yc,Trace.costThen,Trace.costThen]
    rw [waLen,wbLen] at uc
    change _ ≤ 8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21)))+
      a.length*(a.length+2)+b.length*(b.length+2)+24*r+2
    have hlen : guards.length = 2 := rfl
    rw [hlen] at zc
    change _+(_+(_+1)) ≤ _
    omega

/-- Generate the two shared truth-value units in three kernel steps
    plus one permutation; neither unit is assumed in the original CNF. -/
theorem emitBooleanSeeds (base : Nat) (hf : Bounded base f) :
    ∃ g, ∃ e : Emission f g, Bounded (base+2) g ∧
      [(base,true)] ∈ g ∧ [(base+1,false)] ∈ g ∧ e.cost = 4 := by
  let f1 : Cnf := [(base,true)]::f
  have h1 : Bounded (base+1) f1 := by
    intro c hc l hl
    rcases List.mem_cons.mp hc with rfl | orig
    · obtain rfl := List.mem_singleton.mp hl
      exact Nat.lt_succ_self _
    · exact Nat.lt_trans (hf _ orig _ hl) (Nat.lt_succ_self _)
  let f2 : Cnf := ext (base+1) (base,false) (base,false) ++ f1
  have h2 : Bounded (base+2) f2 := h1.andGate (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  have gate : [(base+1,false),(base,false)] ∈ f2 := by simp [f2,ext]
  let perm : Clause := [(base,false),(base+1,false)]
  let f3 := perm::f2
  let p : Trace f2 f3 := .weak (b := perm) gate
    (by intro l h; simpa [perm,or_comm] using h) .nil
  have one : [(base,true)] ∈ f3 := by simp [f3,f2,f1]
  let neg : Clause := [(base+1,false)]
  let f4 := neg::f3
  let q : Trace f3 f4 := .res (s := true) one (List.mem_cons_self ..) .nil
  have h4 : Bounded (base+2) f4 := by
    intro c hc l hl
    rcases List.mem_cons.mp hc with rfl | older
    · obtain rfl := List.mem_singleton.mp hl
      exact Nat.lt_succ_self _
    rcases List.mem_cons.mp older with rfl | orig
    · simp only [perm,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> omega
    · exact h2 _ orig _ hl
  let all : Emission f f4 := .truth hf.fresh
    (.gate h1.fresh (by omega) (by omega) (.batch (p.thenDo q) .nil))
  exact ⟨f4,all,h4,q.keep _ one,List.mem_cons_self ..,rfl⟩

/-- No pre-derived input clauses: the pair exclusion is an actual
    extension/resolution emission from the given original CNF. -/
theorem emitFlatConflictFromCnf (ws : List Nat) (a b : Affine.System)
    (apart : Affine.Apart ws.length a b) (bounded : ∀ j ∈ ws, j < n)
    (hf : Bounded n f) :
    let r := a.length+b.length
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hitA hitB : Fin m,
      m = n+2+ws.length*(5*(2*r+1))+r ∧
      (∀ v, v (n+1) = false → v n = true →
        p.evaluate v hitA.val = Affine.holds a (ws.map v) ∧
        p.evaluate v hitB.val = Affine.holds b (ws.map v)) ∧
      ∃ g, ∃ e : Emission f g, [(hitA.val,false),(hitB.val,false)] ∈ g ∧
        e.cost ≤ 4+(ws.length*(5*(2*r+1))+r)+
          (8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21)))+
            a.length*(a.length+2)+b.length*(b.length+2)+24*r+2) := by
  dsimp only
  obtain ⟨stem,s,h,one,zero,sc⟩ := emitBooleanSeeds n hf
  obtain ⟨m,p,hitA,hitB,sz,sem,g,t,denied,tc⟩ :=
    emitFlatConflict (n := n+2) (f := stem) ws a b apart (fun j hj => by have := bounded j hj; omega)
      ⟨n+1,by omega⟩ ⟨n,by omega⟩ zero one
  let batch := p.emit h
  let suffix : Emission stem g :=
    -- The gates are fresh relative to the already-emitted truth units.
    Emission.append batch (.batch t .nil)
  refine ⟨m,p,hitA,hitB,sz,sem,g,s.append suffix,denied,?_⟩
  have pc := p.emitCost h
  rw [Emission.costAppend,sc]
  change 4+(batch.append (.batch t .nil)).cost ≤ _
  rw [Emission.costAppend]
  change 4+((p.emit h).cost+(t.cost+0)) ≤ _
  omega

private def negateEquation (e : Affine.Equation) : Affine.Equation := ⟨e.bits,!e.rhs⟩

private theorem singletonNegation (e : Affine.Equation) (x : List Bool) :
    Affine.holds [negateEquation e] x = Affine.deficit e x := by
  change (!(Affine.deficit (negateEquation e) x) && true) = Affine.deficit e x
  unfold Affine.deficit negateEquation Affine.bx
  change (!((Affine.dot e.bits x) != !e.rhs) && true) = ((Affine.dot e.bits x) != e.rhs)
  generalize Affine.dot e.bits x = d
  cases d <;> cases e.rhs <;> rfl

/-- A source flat entails the target equation exactly when it is
    disjoint from the negated target. Reuse the same ER construction
    and return a gate for the actual target violation. -/
theorem emitFlatEntailmentFromCnf (ws : List Nat) (a : Affine.System) (target : Affine.Equation)
    (entails : ∀ x, x.length = ws.length → Affine.holds a x = true → Affine.ok target x = true)
    (bounded : ∀ j ∈ ws, j < n) (hf : Bounded n f) :
    let r := a.length+1
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hit violates : Fin m,
      m = n+2+ws.length*(5*(2*r+1))+r ∧
      (∀ v, v (n+1) = false → v n = true →
        p.evaluate v hit.val = Affine.holds a (ws.map v) ∧
        p.evaluate v violates.val = Affine.deficit target (ws.map v)) ∧
      ∃ g, ∃ e : Emission f g, [(hit.val,false),(violates.val,false)] ∈ g ∧
        e.cost ≤ 4+(ws.length*(5*(2*r+1))+r)+
          (8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21)))+
            a.length*(a.length+2)+3+24*r+2) := by
  have apart : Affine.Apart ws.length a [negateEquation target] := by
    intro x hx h
    rw [singletonNegation]
    have yes := entails x hx h
    simpa [Affine.ok] using yes
  obtain ⟨m,p,hit,bad,sz,sem,g,e,denied,ec⟩ :=
    emitFlatConflictFromCnf ws a [negateEquation target] apart bounded hf
  refine ⟨m,p,hit,bad,sz,?_,g,e,denied,ec⟩
  intro v lo hi
  obtain ⟨first,second⟩ := sem v lo hi
  exact ⟨first,second.trans (singletonNegation _ _)⟩

private def fullLeft : Affine.System :=
  [⟨[true],false⟩,⟨[false,true],false⟩,⟨[false,false,true],true⟩]
private def fullRight : Affine.System := [⟨[true,true],true⟩]

/-- The third variable occurs only in the left flat and cannot be used
    by the cancellation witness. It still changes that flat's hit value. -/
example : ∃ m, ∃ p : Circuit 5 m, ∃ hitA hitB : Fin m,
    (∀ v, v 0 = false → v 1 = true → v 2 = false → v 3 = false →
      p.evaluate v hitA.val = v 4) ∧
    ∃ g, ∃ _ : Trace (p.output [[(0,false)],[(1,true)]]) g,
      [(hitA.val,false),(hitB.val,false)] ∈ g := by
  have apart : Affine.Apart 3 fullLeft fullRight := by
    intro x hx
    cases x with
    | nil => cases hx
    | cons a tail =>
      cases tail with
      | nil => cases hx
      | cons b tail =>
        cases tail with
        | nil => cases hx
        | cons c tail =>
          cases tail with
          | nil => cases a <;> cases b <;> cases c <;> decide
          | cons d tail => simp at hx
  obtain ⟨m,p,hitA,hitB,_,sem,g,t,denied,_⟩ :=
    emitFlatConflict (n := 5) (f := [[(0,false)],[(1,true)]])
      [2,3,4] fullLeft fullRight apart
      (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> decide)
      0 1 (by decide) (by decide)
  refine ⟨m,p,hitA,hitB,?_,g,t,denied⟩
  intro v lo hi a b
  have hit := (sem v lo hi).1
  rw [hit]
  simp only [List.map_cons,List.map_nil,a,b]
  generalize v 4 = z
  cases z <;> rfl

private def routeFlat : Affine.System := [⟨[true,true],false⟩,⟨[false,true,true],false⟩]
private def routeTarget : Affine.Equation := ⟨[true,false,true],false⟩

/-- x=y and y=z entail x=z. The proof starts from the empty arena. -/
example : ∃ m, ∃ hit bad : Fin m, ∃ g, ∃ _ : Emission [] g,
    [(hit.val,false),(bad.val,false)] ∈ g := by
  have valid (x : List Bool) (hx : x.length = 3) :
      Affine.holds routeFlat x = true → Affine.ok routeTarget x = true := by
    cases x with
    | nil => cases hx
    | cons a tail =>
      cases tail with
      | nil => cases hx
      | cons b tail =>
        cases tail with
        | nil => cases hx
        | cons c tail =>
          cases tail with
          | nil => cases a <;> cases b <;> cases c <;> decide
          | cons _ _ => simp at hx
  obtain ⟨m,_,hit,bad,_,_,g,e,cl,_⟩ :=
    emitFlatEntailmentFromCnf (n := 3) (f := []) [0,1,2] routeFlat routeTarget valid
      (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> decide) (by simp [Bounded])
  exact ⟨m,hit,bad,g,e,cl⟩

end HittingXor.ER
