import HittingXor.PrefixCountGates

namespace HittingXor.ER

/-- Projected deficit = original deficit XOR (active head AND pivot deficit).
    The same three lanes name real input rows, not extra propositional premises. -/
structure RowLink (r : Nat) where
  projected : Fin r
  original : Fin r
  pivot : Fin r
  active : Bool

private def triple (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

private theorem tripleIndex (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

def RowLink.rule (link : RowLink r) : ParityRule (r+0*(r+1)) :=
  ⟨3,by decide,
    triple (sharedTerm 0 link.projected) (sharedTerm 0 link.original) (sharedTerm 0 link.pivot),
    fun v => v 0 == xor (v 1) (link.active && v 2)⟩

/-- This coefficient-level check is established once for RHS bits and then
    for each active raw coordinate. It does not quantify over assignments. -/
def RowLink.coherent (link : RowLink r) (bits : Fin r → Bool) : Prop :=
  bits link.projected = xor (bits link.original) (link.active && bits link.pivot)

private theorem RowLink.seed (link : RowLink r) (bits : Fin r → Bool) (h : link.coherent bits)
    (empty : Fin 0 → Fin r → Bool) :
    link.rule.valid (fun i => multiBits empty bits (link.rule.index i)) = true := by
  simpa [RowLink.rule,triple,RowLink.coherent] using h

private theorem RowLink.preserve (link : RowLink r) (bits : Fin r → Bool) (h : link.coherent bits)
    (empty : Fin 0 → Fin r → Bool) :
    link.rule.Preserved (multiBits empty bits) := by
  intro row v
  change (Fin 3 → Bool) at row
  have v' : row 0 = xor (row 1) (link.active && row 2) := by
    simpa [RowLink.rule] using v
  change (xor (row 0) (multiBits empty bits (sharedTerm 0 link.projected)) ==
      xor (xor (row 1) (multiBits empty bits (sharedTerm 0 link.original)))
        (link.active && xor (row 2) (multiBits empty bits (sharedTerm 0 link.pivot)))) = true
  simp only [multiBitsTerm,v']
  unfold RowLink.coherent at h
  rw [h]
  cases link.active <;> cases row 1 <;> cases row 2 <;>
    cases bits link.original <;> cases bits link.pivot <;> decide

private theorem RowLink.clause (link : RowLink r) (w : Wiring (r+0*(r+1)) n)
    (hr : link.rule.Holds f w) (bit : Bool) :
    [((w (sharedTerm 0 link.projected)).val,!bit),
     ((w (sharedTerm 0 link.original)).val,bit),
     ((w (sharedTerm 0 link.pivot)).val,true)] ∈ f := by
  let bad : Fin 3 → Bool := triple bit (!bit) false
  have badRow : link.rule.valid bad = false := by
    cases bit <;> simp [bad,RowLink.rule,triple]
  have h := hr bad badRow
  have e : forbidState (fun i => (w (link.rule.index i)).val) bad =
      [((w (sharedTerm 0 link.projected)).val,!bit),
       ((w (sharedTerm 0 link.original)).val,bit),
       ((w (sharedTerm 0 link.pivot)).val,true)] := by
    cases bit <;> rfl
  rwa [e] at h

/-- Generate conditional row equalities in one parity pass. The proof
    enumerates only the three lanes of one row and the current coordinate. -/
theorem emitAffineLinkScan (ws : List Nat) (rows : Fin r → Affine.Equation)
    (links : List (RowLink r)) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (rhsOk : ∀ l ∈ links, l.coherent (fun i => (rows i).rhs))
    (coeffOk : ∀ j : Fin ws.length, ∀ l ∈ links,
      l.coherent (fun i => (rows i).bits[j.val]?.getD false)) :
    ∃ m, ∃ p : Circuit base m, ∃ w : Wiring (r+0*(r+1)) m,
      m = base+ws.length*(5*r) ∧
      (∀ v, v truth.val = true → v zero.val = false → ∀ i,
        p.evaluate v (w (sharedTerm 0 i)).val = Affine.deficit (rows i) (ws.map v)) ∧
      ∃ g, ∃ t : Trace (p.output f) g, Bounded m g ∧
        t.cost ≤ 8*links.length+ws.length*(links.length*(128*(35*r+21))) ∧
        (∀ l ∈ links, ∀ bit,
          [((w (sharedTerm 0 l.projected)).val,!bit),
           ((w (sharedTerm 0 l.original)).val,bit),
           ((w (sharedTerm 0 l.pivot)).val,true)] ∈ g) := by
  let pick : Fin 0 → Fin r → Bool := fun i => i.elim0
  let rules := links.map RowLink.rule
  let bits := multiBits pick (fun i => (rows i).rhs)
  let seed : Wiring (r+0*(r+1)) base := fun i => if bits i then truth else zero
  have unit (i : Fin (r+0*(r+1))) : [((seed i).val,bits i)] ∈ f := by
    unfold seed
    cases e : bits i
    · simpa [e] using hFalse
    · simpa [e] using hTruth
  obtain ⟨g,init,prior,ic⟩ := seedSharedParity seed bits rules unit (by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact l.seed _ (rhsOk l hl) pick)
  let xs := multiCoords ws rows pick
  have xsPoint (x : SharedCoordinate (r+0*(r+1))) (h : x ∈ xs) :
      ∃ j : Fin ws.length, x =
        (ws[j.val],multiBits pick (fun i => (rows i).bits[j.val]?.getD false)) := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨⟨j,by simpa [xs,multiCoords] using hj⟩,?_⟩
    simp [xs,multiCoords,List.getElem_ofFn]
  obtain ⟨m,p,w,len,ev,h,steps,all,sc⟩ := emitSharedParity xs
    (fun x hx => by
      obtain ⟨j,rfl⟩ := xsPoint x hx
      exact small _ (List.getElem_mem j.isLt))
    seed rules prior (by
      intro x hx q hq
      obtain ⟨j,rfl⟩ := xsPoint x hx
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
      exact l.preserve _ (coeffOk j l hl) pick)
  obtain ⟨stem,u,inc,uc⟩ := init.rebase (p.output f) (p.keep f)
  obtain ⟨out,z,last,zc⟩ := steps.rebase stem (p.outputSub f g stem u.keep inc)
  obtain ⟨final,proof,bound,price,keep⟩ := (u.thenDo z).keepArena (p.outputBound hf)
  refine ⟨m,p,w,?_,?_,final,proof,bound,?_,?_⟩
  · simpa [xs,multiCoords] using len
  · intro v hOne hZero i
    rw [ev,multiTermScan]
    have b : v (seed (sharedTerm 0 i)).val = (rows i).rhs := by
      simp only [seed,bits,multiBitsTerm]
      cases e : (rows i).rhs <;> simp [e,hOne,hZero]
    rw [b]
    unfold Affine.deficit Affine.bx
    cases a : (rows i).rhs <;> cases b : Affine.dot (rows i).bits (ws.map v) <;> rfl
  · rw [price,Trace.costThen,uc,zc]
    have hx : xs.length = ws.length := by simp [xs,multiCoords]
    have hr : rules.length = links.length := by simp [rules]
    simpa only [hx,hr,Nat.zero_mul,Nat.add_zero] using Nat.add_le_add ic sc
  · intro l hl bit
    apply keep _ (last _ (l.clause w (all _ (List.mem_map.mpr ⟨l,hl,rfl⟩)) bit))
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (w (sharedTerm 0 l.projected)).isLt
    · exact (w (sharedTerm 0 l.original)).isLt
    · exact (w (sharedTerm 0 l.pivot)).isLt

private theorem paddedAdd (a b : List Bool) (j : Nat) :
    (Affine.addBits a b)[j]?.getD false = xor (a[j]?.getD false) (b[j]?.getD false) := by
  induction j generalizing a b with
  | zero => cases a <;> cases b <;> simp [Affine.addBits,Affine.bx]
  | succ j ih => cases a <;> cases b <;> simp [Affine.addBits,ih]

def projectedLane (i : Fin k) : Fin (2*k) := ⟨i.val,by have := i.isLt; omega⟩
def restrictedLane (i : Fin k) : Fin (2*k) := ⟨k+i.val,by have := i.isLt; omega⟩

def pivotRows (rs : Affine.System) (p : Affine.Equation) (bit : Bool) :
    Fin (2*rs.length) → Affine.Equation :=
  fun i => if h : i.val < rs.length then Affine.eliminate p rs[i.val]
    else Affine.restrict (rs[i.val-rs.length]'(by have := i.isLt; omega)) bit

@[simp] theorem pivotRows_projected (rs : Affine.System) (p : Affine.Equation) (bit : Bool)
    (i : Fin rs.length) : pivotRows rs p bit (projectedLane i) = Affine.eliminate p rs[i.val] := by
  simp [pivotRows,projectedLane,i.isLt]

@[simp] theorem pivotRows_restricted (rs : Affine.System) (p : Affine.Equation) (bit : Bool)
    (i : Fin rs.length) : pivotRows rs p bit (restrictedLane i) = Affine.restrict rs[i.val] bit := by
  have h : ¬ rs.length+i.val < rs.length := by omega
  have e : rs.length+i.val-rs.length = i.val := by omega
  simp [pivotRows,restrictedLane,i.isLt,h,e]

def pivotRowLink (rs : Affine.System) (pivot i : Fin rs.length) : RowLink (2*rs.length) :=
  ⟨projectedLane i,restrictedLane i,restrictedLane pivot,Affine.head rs[i.val]⟩

private theorem pivotRhs (p e : Affine.Equation) (pHead : Affine.head p = true) (b : Bool) :
    (Affine.eliminate p e).rhs =
      xor (Affine.restrict e b).rhs (Affine.head e && (Affine.restrict p b).rhs) := by
  cases h : Affine.head e <;> cases b <;> cases he : e.rhs <;> cases hp : p.rhs <;>
    simp [Affine.eliminate,Affine.restrict,pHead,h,he,hp,Affine.bx]

private theorem pivotCoeff (p e : Affine.Equation) (b : Bool) (j : Nat) :
    (Affine.eliminate p e).bits[j]?.getD false =
      xor ((Affine.restrict e b).bits[j]?.getD false)
        (Affine.head e && (Affine.restrict p b).bits[j]?.getD false) := by
  cases h : Affine.head e <;> simp [Affine.eliminate,Affine.restrict,h,paddedAdd]

/-- The guarded equalities for a concrete pivot are derived from the
    original equations. The pivot residual is allocated once and shared by
    every row, even when the projection contains dependent or zero rows. -/
theorem emitPivotRowStage (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length) (b : Bool)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let r := 2*rs.length
    ∃ m, ∃ c : Circuit base m, ∃ ids : Wiring (r+0*(r+1)) m,
      m = base+ws.length*(5*r) ∧
      (∀ v, v truth.val = true → v zero.val = false → ∀ i,
        c.evaluate v (ids (sharedTerm 0 i)).val = Affine.deficit (pivotRows rs rs[pivot.val] b i) (ws.map v)) ∧
      ∃ g, ∃ t : Trace (c.output f) g, Bounded m g ∧
        t.cost ≤ 8*rs.length+ws.length*(rs.length*(128*(35*r+21))) ∧
        (∀ (i : Fin rs.length) bit,
          [((ids (sharedTerm 0 (projectedLane i))).val,!bit),
           ((ids (sharedTerm 0 (restrictedLane i))).val,bit),
           ((ids (sharedTerm 0 (restrictedLane pivot))).val,true)] ∈ g) := by
  let links := List.ofFn (pivotRowLink rs pivot)
  have seen (l : RowLink (2*rs.length)) (h : l ∈ links) :
      ∃ i, l = pivotRowLink rs pivot i := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    unfold links
    rw [List.getElem_ofFn]
    exact ⟨_,rfl⟩
  obtain ⟨m,c,ids,sz,sem,g,t,arena,cost,cl⟩ :=
    emitAffineLinkScan ws (pivotRows rs rs[pivot.val] b) links truth zero hTruth hFalse small hf
      (fun l hl => by
        obtain ⟨i,rfl⟩ := seen l hl
        simpa [RowLink.coherent,pivotRowLink] using pivotRhs rs[pivot.val] rs[i.val] pHead b)
      (fun j l hl => by
        obtain ⟨i,rfl⟩ := seen l hl
        simpa [RowLink.coherent,pivotRowLink] using pivotCoeff rs[pivot.val] rs[i.val] b j.val)
  refine ⟨m,c,ids,sz,sem,g,t,arena,by simpa [links] using cost,?_⟩
  intro i bit
  have mem : pivotRowLink rs pivot i ∈ links :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp [links],by simp [links]⟩
  exact cl _ mem bit

/-- Resolving the hit projection with the three-lane link transfers that
    row fact under the pivot-zero guard. Three steps also allow arbitrary
    aliases of the underlying wire IDs. -/
theorem transferProjectedZero (src pivot srcRow to : Nat)
    (proj : [(src,false),(srcRow,false)] ∈ f)
    (link : [(srcRow,true),(to,false),(pivot,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(to,false),(src,false),(pivot,true)] ∈ g ∧ t.cost ≤ 3 := by
  let c : Clause := [(srcRow,false),(src,false)]
  let d : Clause := [(to,false),(pivot,true),(src,false)]
  let e : Clause := [(to,false),(src,false),(pivot,true)]
  let t : Trace f (c::f) := .weak (b := c) proj (by simp [c,or_comm]) .nil
  let u : Trace (c::f) (d::c::f) := .res (s := true) (t.keep _ link) (List.mem_cons_self ..) .nil
  let v : Trace (d::c::f) (e::d::c::f) :=
    .weak (b := e) (List.mem_cons_self ..) (by simp [d,e,or_left_comm]) .nil
  exact ⟨_,t.thenDo (u.thenDo v),List.mem_cons_self ..,by
    simp [Trace.costThen,Trace.cost,t,u,v]⟩

/-- Lift the rowwise elimination identity through a real membership
    conjunction. The guards describe an existing source hit and pivot
    literal; no units assigning either guard are added to the context. -/
theorem guardedProjectedImplies (root src dst pivot : Nat) (rows : List (Nat × Nat))
    (defs : RowAndDefined f root (rows.map Prod.snd) dst)
    (one : [(root,true)] ∈ f)
    (prev : ∀ p ∈ rows, [(src,false),(p.1,false)] ∈ f)
    (links : ∀ p ∈ rows, [(p.1,true),(p.2,false),(pivot,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(dst,true),(src,false),(pivot,true)] ∈ g ∧
      t.cost ≤ 1+27*rows.length := by
  let guards : Clause := [(src,false),(pivot,true)]
  let clauses := rows.map (fun p => (p.2,false)::guards)
  have oneRow (c : Clause) (hc : c ∈ clauses) :
      ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 3 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact transferProjectedZero src pivot p.1 p.2 (prev p hp) (links p hp)
  obtain ⟨g,t,hm,ht⟩ := deriveBatch f clauses 3 oneRow
  have zeros (j : Nat) (hj : j ∈ rows.map Prod.snd) : (j,false)::guards ∈ g := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact hm _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨out,u,h,hu⟩ := (defs.mono t.keep).derive guards (t.keep _ one) zeros
  refine ⟨out,t.thenDo u,h,?_⟩
  rw [Trace.costThen]
  simp only [clauses,List.length_map] at ht
  simp only [List.length_map,guards,List.length_cons,List.length_nil] at hu
  omega

/-- Build both conjunctions on the same existing row wires and derive
    the actual AND-definition clauses relating the two hit IDs:
    child iff parent AND NOT branch-pivot-deficit. -/
theorem emitPivotHitConjunction (rows : List (Fin base × Fin base))
    (root pivot : Fin base) (hp : pivot ∈ rows.map Prod.snd)
    (one : [(root.val,true)] ∈ f) (hf : Bounded base f)
    (links : ∀ p ∈ rows, ∀ bit,
      [(p.1.val,!bit),(p.2.val,bit),(pivot.val,true)] ∈ f) :
    ∃ m, ∃ circuit : Circuit base m, ∃ parent child : Fin m,
      m = base+2*rows.length ∧
      (∀ v,
        circuit.evaluate v parent.val = (v root.val && rows.all (fun p => !v p.1.val)) ∧
        circuit.evaluate v child.val = (v root.val && rows.all (fun p => !v p.2.val))) ∧
      ∃ g, ∃ t : Trace (circuit.output f) g, Bounded m g ∧
        t.cost ≤ 2*(rows.length*(rows.length+1))+55*rows.length+7 ∧
        (∀ cl ∈ ext child.val (parent.val,true) (pivot.val,false), cl ∈ g) := by
  let left := rows.map Prod.fst
  let right := rows.map Prod.snd
  obtain ⟨mid,p,up,sz,ev,g,t,defs,proj,tc⟩ := emitRowAndDefined (f := f) left root
  have le : base ≤ mid := by omega
  let right' := right.map (wordUp le)
  obtain ⟨m,q,child,qs,qv,h,u,qdefs,qproj,uc⟩ :=
    emitRowAndDefined (f := g) right' (wordUp le root)
  have grow : mid ≤ m := by omega
  let parent := wordUp grow up
  let all := p.thenDo q
  let gateEq := p.outputThen q f
  obtain ⟨stem,a,inc,ac⟩ := t.rebase (q.output (p.output f)) (q.keep _)
  obtain ⟨dest,b,bkeep,bc⟩ := u.rebase stem (q.outputSub _ _ _ a.keep inc)
  let shared : Trace (all.output f) dest := gateEq.symm ▸ a.thenDo b
  have input (c : Clause) (hc : c ∈ f) : c ∈ dest := shared.keep _ (all.keep _ _ hc)
  have leftDef : RowAndDefined dest root.val (left.map Fin.val) parent.val :=
    defs.mono (fun c hc => b.keep _ (inc _ hc))
  have rightDef : RowAndDefined dest root.val (right.map Fin.val) child.val := by
    have dd := qdefs.mono bkeep
    simpa [right',List.map_map,Function.comp_def,wordUp] using dd
  have lproj (l : Fin base) (hl : l ∈ left) :
      [(parent.val,false),(l.val,false)] ∈ dest := b.keep _ (inc _ (proj l hl))
  have rproj (l : Fin base) (hl : l ∈ right) :
      [(child.val,false),(l.val,false)] ∈ dest :=
    bkeep _ (qproj (wordUp le l) (List.mem_map.mpr ⟨l,hl,rfl⟩))
  let LR := rows.map (fun (l,r) => (l.val,r.val))
  let RL := rows.map (fun (l,r) => (r.val,l.val))
  have rightEq : LR.map Prod.snd = right.map Fin.val := by simp [LR,right,List.map_map,Function.comp_def]
  have opposite : RL.map Prod.snd = left.map Fin.val := by simp [RL,left,List.map_map,Function.comp_def]
  obtain ⟨x,forward,implyChild,fc⟩ :=
    guardedProjectedImplies root.val parent.val child.val pivot.val LR (rightEq.symm ▸ rightDef)
      (input _ one) (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact lproj l (List.mem_map.mpr ⟨_,hr,rfl⟩)) (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact input _ (links (l,r) hr false))
  let other := rows.map (fun (l,r) => [(r.val,true),(l.val,false),(pivot.val,true)])
  obtain ⟨stage,swap,swapped,pc⟩ := deriveBatch x other 1 (by
    intro c hc
    obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hc
    have h := forward.keep _ (input _ (links (l,r) hr true))
    exact ⟨_,.weak h (by simp [or_assoc,or_left_comm,or_comm]) .nil,
      List.mem_cons_self ..,Nat.le_refl _⟩)
  let frontTrace := forward.thenDo swap
  obtain ⟨y,backward,implyParent,kc⟩ :=
    guardedProjectedImplies root.val child.val parent.val pivot.val RL
      ((opposite.symm ▸ leftDef).mono frontTrace.keep) (frontTrace.keep _ (input _ one)) (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact frontTrace.keep _ (rproj r (List.mem_map.mpr ⟨_,hr,rfl⟩))) (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact swapped _ (List.mem_map.mpr ⟨(l,r),hr,rfl⟩))
  let pre := frontTrace.thenDo backward
  have pivotZero : [(child.val,false),(pivot.val,false)] ∈ y :=
    pre.keep _ (rproj pivot hp)
  let C : Clause := [(pivot.val,true),(parent.val,true),(child.val,false)]
  let D : Clause := [(pivot.val,false),(child.val,false)]
  let E : Clause := [(parent.val,true),(child.val,false),(child.val,false)]
  let G : Clause := [(child.val,false),(parent.val,true)]
  let final : Cnf := G::E::D::C::y
  let closing : Trace y final :=
    .weak (b := C) implyParent (by simp [C,or_assoc,or_left_comm,or_comm]) <|
    .weak (b := D) (List.mem_cons_of_mem _ pivotZero) (by simp [D,or_comm]) <|
    .res (s := true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) <|
    .weak (b := G) (List.mem_cons_self ..) (by simp [G,E,resolvent,or_assoc,or_left_comm,or_comm]) .nil
  let full := shared.thenDo (pre.thenDo closing)
  have relations (c : Clause) (hm : c ∈ ext child.val (parent.val,true) (pivot.val,false)) : c ∈ final := by
    simp only [ext,flip,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact closing.keep _ (backward.keep _ (swap.keep _ implyChild))
    · exact List.mem_cons_self ..
    · exact closing.keep _ pivotZero
  obtain ⟨out,proof,arena,price,keep⟩ := full.keepArena (all.outputBound hf)
  have len : right'.length = rows.length := by simp [right',right]
  refine ⟨m,all,parent,child,?_,?_,out,proof,arena,?_,?_⟩
  · simp only [left,List.length_map] at sz
    rw [len] at qs
    omega
  · intro v
    rw [show all.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v]
    constructor
    · change q.evaluate (p.evaluate v) up.val = _
      rw [q.evaluateBelow _ up.isLt,ev]
      simp [left,List.all_map,Function.comp_def]
    · rw [qv]
      rw [show (p.evaluate v (wordUp le root).val) = v root.val from p.evaluateBelow _ root.isLt]
      simp only [right',right,List.all_map]
      have predicates : (((fun l => !p.evaluate v l.val) ∘ wordUp le) ∘ Prod.snd) =
          (fun pair : Fin base × Fin base => !v pair.2.val) := by
        funext pair
        change (!(p.evaluate v pair.2.val)) = !v pair.2.val
        rw [p.evaluateBelow _ pair.2.isLt]
      rw [predicates]
  · have ec {x y z : Cnf} (eq : x = y) (t : Trace y z) :
        (eq.symm ▸ t : Trace x z).cost = t.cost := by cases eq; rfl
    have outputCost : shared.cost = t.cost+u.cost := by
      unfold shared
      rw [ec gateEq,Trace.costThen,ac,bc]
    have four : closing.cost = 4 := rfl
    simp only [left,List.length_map] at tc
    rw [len] at uc
    simp only [LR,RL,other,List.length_map] at fc kc pc
    rw [price]
    simp only [full,pre,frontTrace,Trace.costThen,outputCost,four]
    omega
  · intro cl h
    apply keep _ (relations _ h)
    intro l hl
    have b : Bounded m (ext child.val (parent.val,true) (pivot.val,false) ++ []) := by
      intro c hc lit hit
      simp only [ext,flip,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      all_goals rcases hit with rfl | rfl | rfl
      all_goals first | exact child.isLt | exact parent.isLt |
        exact Nat.lt_of_lt_of_le pivot.isLt (Nat.le_trans le grow)
    exact b cl (List.mem_append.mpr (.inl h)) l hl

/-- From a projected boundary and its chosen pivot, emit the guarded
    parent/child membership relation without assuming any CNF row or
    conjunction relationship. The selector is the *same* restricted
    pivot row that the child conjunction consumes. -/
theorem emitPivotMaskStage (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length) (b : Bool)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let k := rs.length
    let r := 2*k
    ∃ m, ∃ p : Circuit base m, ∃ parent child selector : Fin m,
      ∃ g, ∃ e : Emission f g,
        m = base+ws.length*(5*r)+r ∧ Bounded m g ∧
        e.cost ≤ ws.length*(5*r)+r+8*k+ws.length*(k*(128*(35*r+21)))+
          2*(k*(k+1))+55*k+7 ∧
        (∀ c ∈ ext child.val (parent.val,true) (selector.val,false), c ∈ g) ∧
        (∀ v, v truth.val = true → v zero.val = false →
          p.evaluate v parent.val = Affine.holds (rs.map (Affine.eliminate rs[pivot.val])) (ws.map v) ∧
          p.evaluate v child.val = Affine.holds rs (b :: ws.map v) ∧
          p.evaluate v selector.val = xor b (Affine.residual rs[pivot.val] (ws.map v))) := by
  dsimp only
  let k := rs.length
  let r := 2*k
  obtain ⟨mid,rowCircuit,ids,sz,sem,g,scan,bg,sc,link⟩ :=
    emitPivotRowStage ws rs pivot b pHead truth zero hTruth hFalse small hf
  have le : base ≤ mid := by omega
  let pair (i : Fin k) := (ids (sharedTerm 0 (projectedLane i)),ids (sharedTerm 0 (restrictedLane i)))
  let rows := List.ofFn pair
  let root := wordUp le truth
  let pivotId := (pair pivot).2
  have pairMem (i : Fin k) : pair i ∈ rows :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp [rows],by simp [rows]⟩
  have pv : pivotId ∈ rows.map Prod.snd := List.mem_map.mpr ⟨_,pairMem pivot,rfl⟩
  let scanOnly : Emission (rowCircuit.output f) g := .batch scan .nil
  let scanned := (rowCircuit.emit hf).append scanOnly
  have rootTrue : [(root.val,true)] ∈ g := scanned.keep _ hTruth
  obtain ⟨m,andCircuit,parent,child,asz,andSem,out,proof,arena,pc,extFacts⟩ :=
    emitPivotHitConjunction rows root pivotId pv rootTrue bg (by
      intro p hp bit
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
      unfold rows
      rw [List.getElem_ofFn]
      exact link ⟨i,by simpa [rows] using hi⟩ bit)
  have grow : mid ≤ m := by omega
  let selector := wordUp grow pivotId
  let all := rowCircuit.thenDo andCircuit
  let finish : Emission (andCircuit.output g) out := .batch proof .nil
  let em := scanned.append ((andCircuit.emit bg).append finish)
  have rowLen : rows.length = k := by simp [rows]
  rw [rowLen] at asz pc
  refine ⟨m,all,parent,child,selector,out,em,by omega,arena,?_,extFacts,?_⟩
  · have a := rowCircuit.emitCost hf
    have z := andCircuit.emitCost bg
    simp only [em,scanned,scanOnly,finish,Emission.costAppend,Emission.cost]
    change (rowCircuit.emit hf).cost + base = mid at a
    change (andCircuit.emit bg).cost + mid = m at z
    change mid = base+ws.length*(5*r) at sz
    change m = mid+r at asz
    change scan.cost ≤ 8*k+ws.length*(k*(128*(35*r+21))) at sc
    change _ ≤ ws.length*(5*r)+r+8*k+ws.length*(k*(128*(35*r+21)))+
      2*(k*(k+1))+55*k+7
    omega
  · intro v h1 h0
    let w := ws.map v
    let rv := rowCircuit.evaluate v
    rw [show all.evaluate v = andCircuit.evaluate rv from rowCircuit.evaluateThen _ v]
    have rootEval : rv root.val = true := (rowCircuit.evaluateBelow v truth.isLt).trans h1
    obtain ⟨l,h⟩ := andSem rv
    have left (i : Fin k) : rv (pair i).1.val = Affine.deficit (Affine.eliminate rs[pivot.val] rs[i.val]) w := by
      exact (sem v h1 h0 (projectedLane i)).trans (by rw [pivotRows_projected])
    have right (i : Fin k) : rv (pair i).2.val = Affine.deficit (Affine.restrict rs[i.val] b) w := by
      exact (sem v h1 h0 (restrictedLane i)).trans (by rw [pivotRows_restricted])
    have leftForm : rows.all (fun p => !rv p.1.val) =
        Affine.holds (rs.map (Affine.eliminate rs[pivot.val])) w := by
      have eq : rows.map (fun p => !rv p.1.val) =
          rs.map (fun e => Affine.ok (Affine.eliminate rs[pivot.val] e) w) := by
        apply List.ext_getElem (by simp [rowLen,k])
        intro i hi hj
        unfold rows
        rw [List.getElem_map,List.getElem_ofFn,List.getElem_map]
        exact congrArg Bool.not (left ⟨i,by simpa using hj⟩)
      unfold Affine.holds
      simpa [List.all_map,Function.comp_def] using congrArg (fun a : List Bool => a.all id) eq
    have rightForm : rows.all (fun p => !rv p.2.val) = Affine.holds rs (b::w) := by
      have eq : rows.map (fun p => !rv p.2.val) = rs.map (fun e => Affine.ok e (b::w)) := by
        apply List.ext_getElem (by simp [rowLen,k])
        intro i hi hj
        unfold rows
        rw [List.getElem_map,List.getElem_ofFn,List.getElem_map]
        have ii : i < rs.length := by simpa using hj
        exact (congrArg Bool.not (right ⟨i,ii⟩)).trans
          (Affine.restrictCorrect (rs[i]'ii) b w)
      unfold Affine.holds
      simpa [List.all_map,Function.comp_def] using congrArg (fun a : List Bool => a.all id) eq
    rw [l,h,rootEval,Bool.true_and,Bool.true_and,leftForm,rightForm]
    refine ⟨rfl,rfl,?_⟩
    change andCircuit.evaluate rv pivotId.val = _
    rw [andCircuit.evaluateBelow _ pivotId.isLt]
    have d := right pivot
    change rv pivotId.val = Affine.deficit (Affine.restrict rs[pivot.val] b) w at d
    rw [d]
    have e := Affine.restrictCorrect rs[pivot.val] b w
    unfold Affine.ok at e
    have eqDef := Bool.not_inj e
    rw [eqDef,Affine.evalCons,pHead]
    rfl

end HittingXor.ER
