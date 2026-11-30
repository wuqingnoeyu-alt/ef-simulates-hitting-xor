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
theorem emitAffineRulesScan (ws : List Nat) (rows : Fin r → Affine.Equation)
    (rules : List (ParityRule (r+0*(r+1)))) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f)
    (rhsOk : ∀ q ∈ rules, q.valid (fun i => multiBits (fun e : Fin 0 => e.elim0)
      (fun j => (rows j).rhs) (q.index i)) = true)
    (coeffOk : ∀ j : Fin ws.length, ∀ q ∈ rules, q.Preserved
      (multiBits (fun e : Fin 0 => e.elim0) (fun i => (rows i).bits[j.val]?.getD false))) :
    ∃ m, ∃ p : Circuit base m, ∃ w : Wiring (r+0*(r+1)) m,
      m = base+ws.length*(5*r) ∧
      (∀ v, v truth.val = true → v zero.val = false → ∀ i,
        p.evaluate v (w (sharedTerm 0 i)).val = Affine.deficit (rows i) (ws.map v)) ∧
      (∀ i, ParityLaneScan (p.output []) base m (rowSeed truth.val zero.val (rows i))
        (rowCoordinates ws (rows i)) (w (sharedTerm 0 i)).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g, Bounded m g ∧
        t.cost ≤ 8*rules.length+ws.length*(rules.length*(128*(35*r+21))) ∧
        (∀ q ∈ rules, q.Holds g w) := by
  let pick : Fin 0 → Fin r → Bool := fun i => i.elim0
  let bits := multiBits pick (fun i => (rows i).rhs)
  let seed : Wiring (r+0*(r+1)) base := fun i => if bits i then truth else zero
  have unit (i : Fin (r+0*(r+1))) : [((seed i).val,bits i)] ∈ f := by
    unfold seed
    cases e : bits i
    · simpa [e] using hFalse
    · simpa [e] using hTruth
  obtain ⟨g,init,prior,ic⟩ := seedSharedParity seed bits rules unit rhsOk
  let xs := multiCoords ws rows pick
  have xsPoint (x : SharedCoordinate (r+0*(r+1))) (h : x ∈ xs) :
      ∃ j : Fin ws.length, x =
        (ws[j.val],multiBits pick (fun i => (rows i).bits[j.val]?.getD false)) := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨⟨j,by simpa [xs,multiCoords] using hj⟩,?_⟩
    simp [xs,multiCoords,List.getElem_ofFn]
  obtain ⟨m,p,w,len,ev,frames,h,steps,all,sc⟩ := emitSharedParity xs
    (fun x hx => by
      obtain ⟨j,rfl⟩ := xsPoint x hx
      exact small _ (List.getElem_mem j.isLt))
    seed rules prior (by
      intro x hx q hq
      obtain ⟨j,rfl⟩ := xsPoint x hx
      exact coeffOk j q hq)
  obtain ⟨stem,u,inc,uc⟩ := init.rebase (p.output f) (p.keep f)
  obtain ⟨out,z,last,zc⟩ := steps.rebase stem (p.outputSub f g stem u.keep inc)
  obtain ⟨final,proof,bound,price,keep⟩ := (u.thenDo z).keepArena (p.outputBound hf)
  refine ⟨m,p,w,?_,?_,?_,final,proof,bound,?_,?_⟩
  · simpa [xs,multiCoords] using len
  · intro v hOne hZero i
    rw [ev,multiTermScan]
    have b : v (seed (sharedTerm 0 i)).val = (rows i).rhs := by
      simp only [seed,bits,multiBitsTerm]
      cases e : (rows i).rhs <;> simp [e,hOne,hZero]
    rw [b]
    unfold Affine.deficit Affine.bx
    cases a : (rows i).rhs <;> cases b : Affine.dot (rows i).bits (ws.map v) <;> rfl
  · intro i
    have h := frames (sharedTerm 0 i)
    rw [show ((xs.map fun x => (x.1,x.2 (sharedTerm 0 i)))) = rowCoordinates ws (rows i) from
      multiCoordsForRow ws rows pick i] at h
    have eq : (seed (sharedTerm 0 i)).val = rowSeed truth.val zero.val (rows i) := by
      simp only [seed,bits,multiBitsTerm,rowSeed]
      cases (rows i).rhs <;> rfl
    rwa [eq] at h
  · rw [price,Trace.costThen,uc,zc]
    have hx : xs.length = ws.length := by simp [xs,multiCoords]
    simpa only [hx,Nat.zero_mul,Nat.add_zero] using Nat.add_le_add ic sc
  · intro q hq row invalid
    apply keep _ (last _ (all q hq row invalid))
    intro lit h
    unfold forbidState at h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_ofFn]
    exact Fin.isLt _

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
  let rules := links.map RowLink.rule
  obtain ⟨m,p,w,sz,sem,_,g,t,bound,cost,inv⟩ :=
    emitAffineRulesScan ws rows rules truth zero hTruth hFalse small hf
      (fun q hq => by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
        exact l.seed _ (rhsOk l hl) _)
      (fun j q hq => by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
        exact l.preserve _ (coeffOk j l hl) _)
  exact ⟨m,p,w,sz,sem,g,t,bound,by simpa [rules] using cost,
    fun l hl bit => l.clause w (inv _ (List.mem_map.mpr ⟨l,hl,rfl⟩)) bit⟩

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

/-- Prove the pivot relation on an already-allocated pair of conjunctions.
    The parent definition is reusable across both branches. -/
theorem emitPivotHitRelation (rows : List (Fin base × Fin base))
    (root pivot : Fin base) (parent child : Fin finish)
    (hp : pivot ∈ rows.map Prod.snd) (one : [(root.val,true)] ∈ f)
    (leftDef0 : RowAndDefined f root.val (rows.map (fun p => p.1.val)) parent.val)
    (rightDef0 : RowAndDefined f root.val (rows.map (fun p => p.2.val)) child.val)
    (lproj : ∀ l ∈ rows.map Prod.fst, [(parent.val,false),(l.val,false)] ∈ f)
    (rproj : ∀ l ∈ rows.map Prod.snd, [(child.val,false),(l.val,false)] ∈ f)
    (links : ∀ p ∈ rows, ∀ bit,
      [(p.1.val,!bit),(p.2.val,bit),(pivot.val,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, t.cost ≤ 55*rows.length+6 ∧
      (∀ cl ∈ ext child.val (parent.val,true) (pivot.val,false), cl ∈ g) := by
  let left := rows.map Prod.fst
  let right := rows.map Prod.snd
  have leftDef : RowAndDefined f root.val (left.map Fin.val) parent.val := by
    simpa [left,List.map_map,Function.comp_def] using leftDef0
  have rightDef : RowAndDefined f root.val (right.map Fin.val) child.val := by
    simpa [right,List.map_map,Function.comp_def] using rightDef0
  let LR := rows.map (fun (l,r) => (l.val,r.val))
  let RL := rows.map (fun (l,r) => (r.val,l.val))
  have rightEq : LR.map Prod.snd = right.map Fin.val := by simp [LR,right,List.map_map,Function.comp_def]
  have opposite : RL.map Prod.snd = left.map Fin.val := by simp [RL,left,List.map_map,Function.comp_def]
  obtain ⟨x,forward,implyChild,fc⟩ :=
    guardedProjectedImplies root.val parent.val child.val pivot.val LR (rightEq.symm ▸ rightDef)
      one (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact lproj l (List.mem_map.mpr ⟨_,hr,rfl⟩)) (by
        intro z hz
        obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hz
        exact links (l,r) hr false)
  let other := rows.map (fun (l,r) => [(r.val,true),(l.val,false),(pivot.val,true)])
  obtain ⟨stage,swap,swapped,pc⟩ := deriveBatch x other 1 (by
    intro c hc
    obtain ⟨⟨l,r⟩,hr,rfl⟩ := List.mem_map.mp hc
    have h := forward.keep _ (links (l,r) hr true)
    exact ⟨_,.weak h (by simp [or_assoc,or_left_comm,or_comm]) .nil,
      List.mem_cons_self ..,Nat.le_refl _⟩)
  let frontTrace := forward.thenDo swap
  obtain ⟨y,backward,implyParent,kc⟩ :=
    guardedProjectedImplies root.val child.val parent.val pivot.val RL
      ((opposite.symm ▸ leftDef).mono frontTrace.keep) (frontTrace.keep _ one) (by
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
  have relations (c : Clause) (hm : c ∈ ext child.val (parent.val,true) (pivot.val,false)) : c ∈ final := by
    simp only [ext,flip,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact closing.keep _ (backward.keep _ (swap.keep _ implyChild))
    · exact List.mem_cons_self ..
    · exact closing.keep _ pivotZero
  refine ⟨final,pre.thenDo closing,?_,relations⟩
  have four : closing.cost = 4 := rfl
  simp only [LR,RL,other,List.length_map] at fc kc pc
  simp only [pre,frontTrace,Trace.costThen,four]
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
  obtain ⟨final,relation,relCost,relations⟩ :=
    emitPivotHitRelation rows root pivot parent child hp (input _ one)
      (by simpa [left,List.map_map,Function.comp_def] using leftDef)
      (by simpa [right,List.map_map,Function.comp_def] using rightDef)
      lproj rproj (fun p hp bit => input _ (links p hp bit))
  let full := shared.thenDo relation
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
    simp only [left,List.length_map] at tc
    rw [len] at uc
    rw [price]
    simp only [full,Trace.costThen,outputCost]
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

def splitLane (tag : Fin 3) (i : Fin k) : Fin (3*k) :=
  ⟨tag.val*k+i.val,by
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt tag.isLt)
    change (tag.val+1)*k ≤ 3*k at h
    rw [Nat.add_mul,Nat.one_mul] at h
    have := i.isLt
    omega⟩

def branchTag (b : Bool) : Fin 3 := if b then 2 else 1

def splitRows (rs : Affine.System) (p : Affine.Equation) :
    Fin (3*rs.length) → Affine.Equation :=
  fun i => let j := i.val % rs.length
    have hj : j < rs.length := Nat.mod_lt _ (by have := i.isLt; omega)
    if i.val < rs.length then Affine.eliminate p rs[j]
    else Affine.restrict rs[j] (2*rs.length ≤ i.val)

@[simp] theorem splitRows_parent (rs : Affine.System) (p : Affine.Equation) (i : Fin rs.length) :
    splitRows rs p (splitLane 0 i) = Affine.eliminate p rs[i.val] := by
  simp [splitRows,splitLane,i.isLt,Nat.mod_eq_of_lt i.isLt]

@[simp] theorem splitRows_child (rs : Affine.System) (p : Affine.Equation) (i : Fin rs.length)
    (b : Bool) : splitRows rs p (splitLane (branchTag b) i) = Affine.restrict rs[i.val] b := by
  have hm : (rs.length+i.val) % rs.length = i.val := by
    rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  have hn : (2*rs.length+i.val) % rs.length = i.val := by
    rw [Nat.mul_comm 2,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  have lo : ¬ rs.length+i.val < rs.length := by omega
  have lo' : ¬ 2*rs.length+i.val < rs.length := by omega
  have hi : ¬ 2*rs.length ≤ rs.length+i.val := by omega
  cases b <;> simp [splitRows,splitLane,branchTag,hm,hn,lo,lo',hi]

private def splitLink (rs : Affine.System) (pivot i : Fin rs.length) (b : Bool) :
    RowLink (3*rs.length) :=
  ⟨splitLane 0 i,splitLane (branchTag b) i,splitLane (branchTag b) pivot,Affine.head rs[i.val]⟩

private def antiRule (left right : Fin r) : ParityRule (r+0*(r+1)) :=
  ⟨2,by decide,(fun i => if i.val = 0 then sharedTerm 0 left else sharedTerm 0 right),
    fun row => xor (row 0) (row 1)⟩

private theorem antiRuleSeed (left right : Fin r) (bits : Fin r → Bool)
    (odd : bits left = !bits right) :
    (antiRule left right).valid (fun j => multiBits (fun i : Fin 0 => i.elim0) bits
      ((antiRule left right).index j)) = true := by
  change xor (multiBits _ bits (sharedTerm 0 left)) (multiBits _ bits (sharedTerm 0 right)) = true
  simp only [multiBitsTerm,odd]
  cases bits right <;> rfl

private theorem antiRulePreserved (left right : Fin r) (bits : Fin r → Bool)
    (same : bits left = bits right) :
    (antiRule left right).Preserved (multiBits (fun i : Fin 0 => i.elim0) bits) := by
  intro row hr
  change (Fin 2 → Bool) at row
  change xor (row 0) (row 1) = true at hr
  change xor (xor (row 0) (multiBits _ bits (sharedTerm 0 left)))
    (xor (row 1) (multiBits _ bits (sharedTerm 0 right))) = true
  simp only [multiBitsTerm,same]
  cases e : row 0 <;> cases d : row 1 <;> cases z : bits right <;> simp_all [xor]

private theorem antiRuleClauses (left right : Fin r) (w : Wiring (r+0*(r+1)) n)
    (holds : (antiRule left right).Holds f w) (b : Bool) :
    [((w (sharedTerm 0 left)).val,b),((w (sharedTerm 0 right)).val,b)] ∈ f := by
  let row : Fin 2 → Bool := fun _ => !b
  have h := holds row (by cases b <;> rfl)
  cases b <;> exact h

/-- One parity network emits all three real row families. Both children
    reference the same projected rows; the two restricted pivot rows are
    proved complementary on their actual gate IDs. -/
theorem emitPivotPairRows (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let k := rs.length
    let r := 3*k
    let jobs := 2*k+1
    ∃ m, ∃ p : Circuit base m, ∃ w : Wiring (r+0*(r+1)) m,
      m = base+ws.length*(5*r) ∧
      (∀ v, v truth.val = true → v zero.val = false → ∀ i,
        p.evaluate v (w (sharedTerm 0 i)).val =
          Affine.deficit (splitRows rs rs[pivot.val] i) (ws.map v)) ∧
      (∀ i, ParityLaneScan (p.output []) base m (rowSeed truth.val zero.val (splitRows rs rs[pivot.val] i))
        (rowCoordinates ws (splitRows rs rs[pivot.val] i)) (w (sharedTerm 0 i)).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g, Bounded m g ∧
        t.cost ≤ 8*jobs+ws.length*(jobs*(128*(35*r+21))) ∧
        (∀ (i : Fin k) (b bit : Bool),
          [((w (sharedTerm 0 (splitLane 0 i))).val,!bit),
           ((w (sharedTerm 0 (splitLane (branchTag b) i))).val,bit),
           ((w (sharedTerm 0 (splitLane (branchTag b) pivot))).val,true)] ∈ g) ∧
        (∀ bit,
          [((w (sharedTerm 0 (splitLane (branchTag false) pivot))).val,bit),
           ((w (sharedTerm 0 (splitLane (branchTag true) pivot))).val,bit)] ∈ g) := by
  dsimp only
  let k := rs.length
  let r := 3*k
  let matrix := splitRows rs rs[pivot.val]
  let a := splitLane (branchTag false) pivot
  let b := splitLane (branchTag true) pivot
  let anti := antiRule a b
  let rrules (side : Bool) := List.ofFn (fun i : Fin k => (splitLink rs pivot i side).rule)
  let rules : List (ParityRule (r+0*(r+1))) := anti :: (rrules false ++ rrules true)
  have casesRule (q : ParityRule (r+0*(r+1))) (h : q ∈ rules) :
      q = anti ∨ ∃ (side : Bool) (i : Fin k), q = (splitLink rs pivot i side).rule := by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Or.inl rfl
    · rcases List.mem_append.mp hm with left | right
      · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp left
        exact Or.inr ⟨false,⟨i,by simpa [rrules] using hi⟩,List.getElem_ofFn ..⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp right
        exact Or.inr ⟨true,⟨i,by simpa [rrules] using hi⟩,List.getElem_ofFn ..⟩
  have pivotNeg : (matrix a).rhs = !(matrix b).rhs := by
    change (splitRows rs rs[pivot.val] a).rhs = !(splitRows rs rs[pivot.val] b).rhs
    simp only [a,b,splitRows_child]
    cases h : rs[pivot.val].rhs <;> simp [Affine.restrict,pHead,Affine.bx,h]
  have seedOK (q : ParityRule (r+0*(r+1))) (hq : q ∈ rules) :
      q.valid (fun i => multiBits (fun e : Fin 0 => e.elim0)
        (fun j => (matrix j).rhs) (q.index i)) = true := by
    rcases casesRule q hq with rfl | ⟨side,i,rfl⟩
    · exact antiRuleSeed a b _ pivotNeg
    · apply RowLink.seed
      simpa [matrix,RowLink.coherent,splitLink] using pivotRhs rs[pivot.val] rs[i.val] pHead side
  have colOK (j : Fin ws.length) (q : ParityRule (r+0*(r+1))) (hq : q ∈ rules) :
      q.Preserved (multiBits (fun e : Fin 0 => e.elim0) (fun i => (matrix i).bits[j.val]?.getD false)) := by
    rcases casesRule q hq with rfl | ⟨side,i,rfl⟩
    · apply antiRulePreserved
      simp [matrix,a,b,Affine.restrict]
    · apply RowLink.preserve
      simpa [matrix,RowLink.coherent,splitLink] using pivotCoeff rs[pivot.val] rs[i.val] side j.val
  obtain ⟨m,p,w,sz,sem,frames,g,t,bg,tc,all⟩ :=
    emitAffineRulesScan ws matrix rules truth zero hTruth hFalse small hf seedOK colOK
  have ruleLen : rules.length = 2*k+1 := by
    simp only [rules,List.length_cons,List.length_append,rrules,List.length_ofFn]
    omega
  rw [ruleLen] at tc
  refine ⟨m,p,w,sz,sem,frames,g,t,bg,tc,?_,fun bit => antiRuleClauses a b w
    (all anti (List.mem_cons_self ..)) bit⟩
  intro i side bit
  have hm : (splitLink rs pivot i side).rule ∈ rrules side :=
    List.mem_iff_getElem.mpr ⟨i.val,by simpa only [rrules,List.length_ofFn] using i.isLt,by simp [rrules]⟩
  have hin : (splitLink rs pivot i side).rule ∈ rules := List.mem_cons_of_mem _ <|
    List.mem_append.mpr (by cases side; exact Or.inl hm; exact Or.inr hm)
  exact (splitLink rs pivot i side).clause w (all _ hin) bit

theorem orientedResolve (p : Nat) (A B a b c : Clause)
    (la : A ∈ f) (rb : B ∈ f)
    (sA : ∀ l ∈ A, l ∈ (p,true)::a) (sB : ∀ l ∈ B, l ∈ (p,false)::b)
    (out : ∀ l ∈ a++b, l ∈ c) :
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 4 := by
  let t : Trace f (c::(a++b)::((p,false)::b)::((p,true)::a)::f) :=
    .weak la sA <|
    .weak (List.mem_cons_of_mem _ rb) sB <|
    .res (s := true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) <|
    .weak (List.mem_cons_self ..) out .nil
  exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩

/-- A complementary pair of actual pivot deficits yields the
    same selector for both child hit definitions. The extra clauses
    are precisely the disjointness and coverage used by term addition. -/
theorem proveSplitHitClauses (parent left right s0 s1 : Nat)
    (lo : ∀ c ∈ ext left (parent,true) (s0,false), c ∈ f)
    (hi : ∀ c ∈ ext right (parent,true) (s1,false), c ∈ f)
    (anti : ∀ b, [(s0,b),(s1,b)] ∈ f) :
    ∃ g, ∃ t : Trace f g, t.cost ≤ 16 ∧
      (∀ c ∈ ext right (parent,true) (s0,true), c ∈ g) ∧
      [(left,false),(right,false)] ∈ g ∧ [(parent,false),(left,true),(right,true)] ∈ g := by
  have hR1 : [(right,true),(parent,false),(s1,true)] ∈ f := hi _ (by simp [ext,flip])
  have hR2 : [(right,false),(s1,false)] ∈ f := hi _ (by simp [ext])
  have hP : [(right,false),(parent,true)] ∈ f := hi _ (by simp [ext])
  have hL1 : [(left,true),(parent,false),(s0,true)] ∈ f := lo _ (by simp [ext,flip])
  have hL2 : [(left,false),(s0,false)] ∈ f := lo _ (by simp [ext])
  obtain ⟨g,a,first,ac⟩ := orientedResolve s1 _ _ [(right,true),(parent,false)] [(s0,false)]
    [(right,true),(parent,false),(s0,false)] hR1 (anti false)
    (by simp [or_assoc,or_comm,or_left_comm]) (by simp [or_comm]) (by simp)
  obtain ⟨h,b,second,bc⟩ := orientedResolve s1 _ _ [(s0,true)] [(right,false)]
    [(right,false),(s0,true)] (a.keep _ (anti true)) (a.keep _ hR2)
    (by simp [or_comm]) (by simp [or_comm]) (by simp [or_comm])
  let ab := a.thenDo b
  obtain ⟨i,c,apart,cc⟩ := orientedResolve s0 _ _ [(right,false)] [(left,false)]
    [(left,false),(right,false)] second (ab.keep _ hL2)
    (by simp [or_comm]) (by simp [or_comm]) (by simp [or_comm])
  obtain ⟨out,d,union,dc⟩ := orientedResolve s0 _ _ [(left,true),(parent,false)]
    [(right,true),(parent,false)] [(parent,false),(left,true),(right,true)]
    (c.keep _ (ab.keep _ hL1)) (c.keep _ (b.keep _ first))
    (by simp [or_assoc,or_comm,or_left_comm]) (by simp [or_assoc,or_comm,or_left_comm])
    (by simp [or_assoc,or_comm,or_left_comm])
  let proof := ab.thenDo (c.thenDo d)
  refine ⟨out,proof,?_,?_,d.keep _ apart,union⟩
  · simp only [proof,ab,Trace.costThen]; omega
  · intro k hk
    simp only [ext,flip,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact d.keep _ (c.keep _ (b.keep _ first))
    · exact proof.keep _ hP
    · exact d.keep _ (c.keep _ second)

/-- Compile both children at once. Neither branch duplicates the parent
    hit, and all membership, disjointness, and union clauses use the
    exact same three output IDs. -/
theorem emitPivotPairStage (ws : List Nat) (rs : Affine.System) (pivot : Fin rs.length)
    (pHead : Affine.head rs[pivot.val] = true) (truth zero : Fin base)
    (hTruth : [(truth.val,true)] ∈ f) (hFalse : [(zero.val,false)] ∈ f)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let k := rs.length
    let r := 3*k
    let jobs := 2*k+1
    ∃ m, ∃ p : Circuit base m, ∃ hits : Wiring 3 m, ∃ selector : Fin m,
      ∃ g, ∃ e : Emission f g,
        m ≤ base+ws.length*(5*r)+r ∧ Bounded m g ∧
        e.cost ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+
          3*(k*(k+1))+110*k+28 ∧
        (∀ c ∈ p.output [], c ∈ g) ∧
        (∀ c ∈ ext (hits 1).val ((hits 0).val,true) (selector.val,false), c ∈ g) ∧
        (∀ c ∈ ext (hits 2).val ((hits 0).val,true) (selector.val,true), c ∈ g) ∧
        [((hits 1).val,false),((hits 2).val,false)] ∈ g ∧
        [((hits 0).val,false),((hits 1).val,true),((hits 2).val,true)] ∈ g ∧
        (∀ v, v truth.val = true → v zero.val = false →
          p.evaluate v (hits 0).val = Affine.holds (rs.map (Affine.eliminate rs[pivot.val])) (ws.map v) ∧
          (∀ b : Bool, p.evaluate v (hits (branchTag b)).val = Affine.holds rs (b :: ws.map v)) ∧
          p.evaluate v selector.val = Affine.residual rs[pivot.val] (ws.map v)) ∧
        RowMask g base m ws (rs.map (Affine.eliminate rs[pivot.val])) truth.val zero.val (hits 0).val ∧
        (∀ b : Bool, RowMask g base m ws (rs.map (fun e => Affine.restrict e b))
          truth.val zero.val (hits (branchTag b)).val) := by
  dsimp only
  let k := rs.length
  let r := 3*k
  let jobs := 2*k+1
  obtain ⟨mid,rows,ids,sz,sem,frames,g,scan,bg,sc,link,anti⟩ :=
    emitPivotPairRows ws rs pivot pHead truth zero hTruth hFalse small hf
  have le : base ≤ mid := by omega
  let root := wordUp le truth
  let row (tag : Fin 3) (i : Fin k) := ids (sharedTerm 0 (splitLane tag i))
  let lists (tag : Fin 3) := List.ofFn (row tag)
  let start : Emission (rows.output f) g := .batch scan .nil
  let appended := (rows.emit hf).append start
  have rootTrue : [(root.val,true)] ∈ g := appended.keep _ hTruth
  obtain ⟨m,hitCircuit,hits,grow,hi,hitSem,h,hitProof,defs,proj,hc⟩ :=
    emitHitFamilyDefined (f := g) lists root k (by intro i; simp [lists])
  let sel (b : Bool) := wordUp grow (row (branchTag b) pivot)
  let all := rows.thenDo hitCircuit
  have embed (c : Clause) (hp : c ∈ g) : c ∈ h := hitProof.keep _ (hitCircuit.keep _ _ hp)
  have split (bb : Bool) :
      ∃ out, ∃ t : Trace h out, t.cost ≤ 55*k+6 ∧
        (∀ c ∈ ext (hits (branchTag bb)).val ((hits 0).val,true) ((sel bb).val,false), c ∈ out) := by
    let pairs := List.ofFn (fun i : Fin k => (row 0 i,row (branchTag bb) i))
    have maps (side : Bool) :
        pairs.map (fun p => if side then p.2 else p.1) =
          lists (if side then branchTag bb else 0) := by
      apply List.ext_getElem (by simp [pairs,lists])
      intro j hj hk
      simp only [pairs,lists,List.getElem_map,List.getElem_ofFn]
      cases side <;> rfl
    have left : pairs.map Prod.fst = lists 0 := maps false
    have right : pairs.map Prod.snd = lists (branchTag bb) := maps true
    have pivotIn : row (branchTag bb) pivot ∈ pairs.map Prod.snd := by
      rw [right]
      exact List.mem_iff_getElem.mpr ⟨pivot.val,by simp [lists,k,pivot.isLt],by simp [lists]⟩
    have leftVal : pairs.map (fun p => p.1.val) = (lists 0).map Fin.val := by
      rw [← left,List.map_map]
      rfl
    have rightVal : pairs.map (fun p => p.2.val) = (lists (branchTag bb)).map Fin.val := by
      rw [← right,List.map_map]
      rfl
    obtain ⟨out,t,tc,rel⟩ := emitPivotHitRelation pairs root (row (branchTag bb) pivot)
      (hits 0) (hits (branchTag bb)) pivotIn (embed _ rootTrue)
      (by rw [leftVal]; exact defs 0)
      (by rw [rightVal]; exact defs (branchTag bb))
      (by simpa only [left] using proj 0)
      (by simpa only [right] using proj (branchTag bb))
      (by
        intro p hp bit
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
        unfold pairs
        rw [List.getElem_ofFn]
        exact embed _ (link ⟨j,by simpa [pairs] using hj⟩ bb bit))
    exact ⟨out,t,by simpa [pairs] using tc,rel⟩
  obtain ⟨a,l,lc,lo⟩ := split false
  obtain ⟨_,rr,rc,hi0⟩ := split true
  obtain ⟨b,right,rKeep,rCost⟩ := rr.rebase a l.keep
  let lr := l.thenDo right
  obtain ⟨c,closure,cc,derived,apart,union⟩ :=
    proveSplitHitClauses (hits 0).val (hits 1).val (hits 2).val (sel false).val (sel true).val
      (fun q qh => right.keep _ (lo q qh)) (fun q qh => rKeep _ (hi0 q qh))
      (fun bit => lr.keep _ (embed _ (anti bit)))
  let extension := hitProof.thenDo (lr.thenDo closure)
  obtain ⟨out,t,arena,tc,keep⟩ := extension.keepArena (hitCircuit.outputBound bg)
  let tail : Emission (hitCircuit.output g) out := .batch t .nil
  let total := appended.append ((hitCircuit.emit bg).append tail)
  have keepGate (outWire : Fin m) (sign : Bool) (q : Clause)
      (extIn : q ∈ ext outWire.val ((hits 0).val,true) ((sel false).val,sign))
      (hq : q ∈ c) : q ∈ out := by
    apply keep _ hq
    intro a ha
    simp only [ext,flip,List.mem_cons,List.not_mem_nil,or_false] at extIn
    rcases extIn with rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    all_goals rcases ha with rfl | rfl | rfl
    all_goals first | exact outWire.isLt | exact (hits 0).isLt | exact (sel false).isLt
  have physical (tag : Fin 3) (adapt : Affine.Equation → Affine.Equation)
      (agree : ∀ i : Fin k, splitRows rs rs[pivot.val] (splitLane tag i) = adapt rs[i.val]) :
      RowMask out base m ws (rs.map adapt) truth.val zero.val (hits tag).val := by
    let idx (i : Fin (rs.map adapt).length) : Fin k := ⟨i.val,by simpa [k] using i.isLt⟩
    let wire (i : Fin (rs.map adapt).length) := (row tag (idx i)).val
    have low (i : Fin (rs.map adapt).length) : wire i < m :=
      Nat.lt_of_lt_of_le (row tag (idx i)).isLt grow
    have defsIn (c : Clause) (hc : c ∈ rows.output []) : c ∈ out := by
      have a : c ∈ rows.output f := rows.outputMonotone (fun _ h => by simp at h) c hc
      have b : c ∈ g := scan.keep _ a
      exact tail.keep _ (hitCircuit.keep _ _ b)
    refine ⟨⟨wire,low,?_,?_,?_⟩⟩
    · intro i
      have h := frames (splitLane tag (idx i))
      rw [agree] at h
      simpa [wire,row,idx,root,wordUp] using h.transport defsIn (Nat.le_refl _) grow
    · have shape : (lists tag).map Fin.val = List.ofFn wire := by
        apply List.ext_getElem (by simp [lists,k])
        intro i a b
        simp [lists,wire,idx]
      rw [← shape]
      exact (defs tag).keepArena (fun c hc hb => keep _ (closure.keep _ (lr.keep _ hc)) hb)
        (fun x hx => by obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx; exact Nat.lt_of_lt_of_le w.isLt grow)
        (hits tag).isLt
    · intro i
      apply keep _ (closure.keep _ (lr.keep _ (proj tag (row tag (idx i)) (by
        apply List.mem_iff_getElem.mpr
        exact ⟨i.val,by simp [lists,idx,k]; exact (idx i).isLt,by simp [lists,idx]⟩))))
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact (hits tag).isLt
      · exact low i
  refine ⟨m,all,hits,sel false,out,total,?_,arena,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change m ≤ base+ws.length*(5*r)+r
    change mid = base+ws.length*(5*r) at sz
    omega
  · have pCost := rows.emitCost hf
    have sCost := hitCircuit.emitCost bg
    change (rows.emit hf).cost + base = mid at pCost
    change (hitCircuit.emit bg).cost + mid = m at sCost
    simp only [total,appended,start,tail,Emission.costAppend,Emission.cost,tc,extension,lr,Trace.costThen,rCost]
    change _ ≤ ws.length*(5*r)+r+8*jobs+ws.length*(jobs*(128*(35*r+21)))+3*(k*(k+1))+110*k+28
    change scan.cost ≤ 8*jobs+ws.length*(jobs*(128*(35*r+21))) at sc
    change mid = base+ws.length*(5*r) at sz
    omega
  · intro clause hc
    have : clause ∈ hitCircuit.output (rows.output []) := (rows.outputThen hitCircuit []).symm ▸ hc
    exact tail.keep _ (hitCircuit.outputMonotone
      (fun q hq => start.keep _ (rows.outputMonotone (fun _ h => by simp at h) _ hq)) _ this)
  · intro q hq
    exact keepGate (hits 1) false q hq (closure.keep _ (right.keep _ (lo q hq)))
  · intro q hq
    exact keepGate (hits 2) true q hq (derived q hq)
  · apply keep _ apart
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact (hits 1).isLt
    · exact (hits 2).isLt
  · apply keep _ union
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (hits 0).isLt
    · exact (hits 1).isLt
    · exact (hits 2).isLt
  · intro v h1 h0
    let rv := rows.evaluate v
    let w := ws.map v
    rw [show all.evaluate v = hitCircuit.evaluate rv from rows.evaluateThen _ v]
    have rootEval : rv root.val = true := (rows.evaluateBelow _ truth.isLt).trans h1
    have emits (tag : Fin 3) :
        hitCircuit.evaluate rv (hits tag).val =
          ((List.ofFn fun i : Fin k => Affine.ok (splitRows rs rs[pivot.val] (splitLane tag i)) w).all id) := by
      rw [hitSem,rootEval,Bool.true_and]
      have eq : (lists tag).map (fun x => !rv x.val) =
          List.ofFn (fun i : Fin k => Affine.ok (splitRows rs rs[pivot.val] (splitLane tag i)) w) := by
        apply List.ext_getElem (by simp [lists])
        intro i hl hr
        simp only [lists,List.getElem_map,List.getElem_ofFn]
        exact congrArg Bool.not (sem v h1 h0 (splitLane tag ⟨i,by simpa using hr⟩))
      simpa [List.all_map,Function.comp_def] using congrArg (fun l : List Bool => l.all id) eq
    have reindex (tag : Fin 3) (pred : Affine.Equation → Bool)
        (byRow : ∀ i : Fin k, Affine.ok (splitRows rs rs[pivot.val] (splitLane tag i)) w = pred rs[i.val]) :
        hitCircuit.evaluate rv (hits tag).val = (rs.map pred).all id := by
      rw [emits]
      congr 1
      apply List.ext_getElem (by simp [k])
      intro i hil hir
      rw [List.getElem_ofFn,List.getElem_map]
      exact byRow ⟨i,by simpa [k] using hir⟩
    refine ⟨?_,?_,?_⟩
    · rw [reindex 0 (fun e => Affine.ok (Affine.eliminate rs[pivot.val] e) w) (by simp)]
      simp [Affine.holds,List.all_map,Function.comp_def,w]
    · intro b
      rw [reindex (branchTag b) (fun e => Affine.ok e (b::w)) (by
        intro i; rw [splitRows_child]; exact Affine.restrictCorrect rs[i.val] b w)]
      simp [Affine.holds,List.all_map,Function.comp_def,w]
    · change hitCircuit.evaluate rv (row (branchTag false) pivot).val = _
      rw [hitCircuit.evaluateBelow _ (row (branchTag false) pivot).isLt]
      have z := sem v h1 h0 (splitLane (branchTag false) pivot)
      change rv (row (branchTag false) pivot).val = _ at z
      rw [z,splitRows_child]
      have e := Bool.not_inj (Affine.restrictCorrect rs[pivot.val] false w)
      change Affine.deficit (Affine.restrict rs[pivot.val] false) w =
        Affine.deficit rs[pivot.val] (false::w) at e
      rw [e,Affine.evalCons]
      simp [Affine.bx,w]

  · exact physical 0 (Affine.eliminate rs[pivot.val]) (splitRows_parent rs rs[pivot.val])
  · intro b
    exact physical (branchTag b) (fun e => Affine.restrict e b)
      (fun i => splitRows_child rs rs[pivot.val] i b)

/-- In the no-pivot case the restricted rows of both children coincide
    exactly. A single physical hit wire therefore serves all three terms;
    only the parent term's power-of-two weight changes. -/
theorem emitNoPivotMask (ws : List Nat) (s : Affine.Summary)
    (hp : Affine.pivot s.rows = none) (truth zero : Fin base)
    (small : ∀ j ∈ ws, j < base) (hf : Bounded base f) :
    let cap := rectangleCap [(Affine.advance s).rows]
    ∃ m, ∃ p : Circuit base m, ∃ hit : Fin m, ∃ g, ∃ e : Emission f g,
      Bounded m g ∧ m ≤ base+ws.length*(5*cap)+cap ∧
      (∀ c ∈ p.output [], c ∈ g) ∧
      e.cost ≤ ws.length*(5*cap)+cap+cap*(cap+1) ∧
      (Affine.advance s).free = s.free+1 ∧
      (∀ v, v truth.val = true → v zero.val = false →
        p.evaluate v hit.val = Affine.holds (Affine.advance s).rows (ws.map v) ∧
        ∀ b : Bool, p.evaluate v hit.val = Affine.holds s.rows (b::ws.map v)) ∧
      RowMask g base m ws (Affine.advance s).rows truth.val zero.val hit.val ∧
      (∀ b : Bool, RowMask g base m ws (s.rows.map (fun e => Affine.restrict e b))
        truth.val zero.val hit.val) := by
  dsimp only
  let projected := Affine.advance s
  let targets := [projected.rows]
  obtain ⟨m,p,_,hits,_,size,sem,g,t,arena,tc,_,masks⟩ :=
    emitStageMasks ws targets small truth zero hf
  let idx : Fin targets.length := ⟨0,by simp [targets]⟩
  let stage : Emission (p.output f) g := .batch t .nil
  have bs : m ≤ base+ws.length*(5*rectangleCap targets)+rectangleCap targets := by
    simpa only [targets,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using size
  refine ⟨m,p,hits idx,g,(p.emit hf).append stage,arena,bs,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    exact stage.keep _ (p.outputMonotone (fun _ h => by simp at h) _ hc)
  · have pc := p.emitCost hf
    change (p.emit hf).cost + base = m at pc
    simp only [targets,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at size tc
    simp only [targets,projected,stage,Emission.costAppend,Emission.cost]
    change _ ≤ ws.length*(5*rectangleCap targets)+rectangleCap targets+
      rectangleCap targets*(rectangleCap targets+1)
    change m ≤ base+ws.length*(5*rectangleCap targets)+rectangleCap targets at size
    change t.cost ≤ rectangleCap targets*(rectangleCap targets+1) at tc
    omega
  · simp [Affine.advance,hp]
  · intro v h1 h0
    have same := (sem v h1 h0).2 idx
    change p.evaluate v (hits idx).val = Affine.holds (Affine.advance s).rows (ws.map v) at same
    refine ⟨same,?_⟩
    intro b
    have z := Affine.stagePlanStep s (ws.map v)
    rw [hp] at z
    exact same.trans (z.2 b).symm

  · exact masks idx
  · intro b
    have same : (Affine.advance s).rows = s.rows.map (fun e => Affine.restrict e b) := by
      simp [Affine.advance,hp]
      intro e he
      have hd := Affine.pivotNone hp e he
      cases b <;> simp [Affine.restrict,hd]
    rw [← same]
    exact masks idx

end HittingXor.ER
