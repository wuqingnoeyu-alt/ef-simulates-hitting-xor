import HittingXor.SelectedParity

namespace HittingXor.ER

private def liftWire' (le : n ≤ m) (i : Fin n) : Fin m :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩

/-- The existing gate definitions for the conjunction, in allocation order.
    There is no semantic proof premise hidden in the chain. -/
inductive RowAndDefined (f : Cnf) (root : Nat) : List Nat → Nat → Prop
  | nil : RowAndDefined f root [] root
  | cons {x tail out : Nat} {xs : List Nat} :
      RowAndDefined f root xs tail → tail < out →
      [(out,true),(tail,false),(x,true)] ∈ f →
      RowAndDefined f root (x::xs) out

theorem RowAndDefined.mono (h : RowAndDefined f root xs out)
    (inc : ∀ c ∈ f, c ∈ g) : RowAndDefined g root xs out := by
  induction h with
  | nil => exact .nil
  | cons _ before h ih => exact .cons ih before (inc _ h)

theorem RowAndDefined.keepArena (h : RowAndDefined f root xs out)
    (keep : ∀ c ∈ f, (∀ a ∈ c, a.1 < n) → c ∈ g)
    (rows : ∀ x ∈ xs, x < n) (last : out < n) : RowAndDefined g root xs out := by
  induction h with
  | nil => exact .nil
  | @cons x mid out xs prior before defn ih =>
    have small : mid < n := Nat.lt_trans before last
    have xsmall : x < n := rows _ (List.mem_cons_self ..)
    refine .cons (ih (fun y hy => rows y (List.mem_cons_of_mem _ hy)) small) before (keep _ defn ?_)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact last
    · exact small
    · exact xsmall

/-- Build the conjunction of the original selected row constraints and
    derive each projection from its fresh AND definitions. -/
theorem emitRowAndDefined (terms : List (Fin n)) (root : Fin n) :
    ∃ m, ∃ p : Circuit n m, ∃ hit : Fin m,
      m = n+terms.length ∧
      (∀ v, p.evaluate v hit.val = (v root.val && terms.all (fun l => !v l.val))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        RowAndDefined g root.val (terms.map Fin.val) hit.val ∧
        (∀ l ∈ terms, [(hit.val,false),(l.val,false)] ∈ g) ∧
        t.cost ≤ terms.length*(terms.length+1) := by
  induction terms with
  | nil => exact ⟨n,.stop,root,by simp,by simp [Circuit.evaluate],_,
      .nil,.nil,by simp,by simp [Trace.cost]⟩
  | cons x xs ih =>
    obtain ⟨mid,p,tail,sz,ev,g,t,oldDef,inv,tc⟩ := ih
    have hx : x.val < mid := by have := x.isLt; omega
    let a : Lit := (tail.val,true)
    let b : Lit := (x.val,false)
    let q : Circuit mid (mid+1) := .gate a b tail.isLt hx .stop
    let defs := q.output (p.output f)
    have go : (p.thenDo q).output f = defs := p.outputThen q f
    obtain ⟨stem,u,inc,uc⟩ := t.rebase defs (q.keep _)
    let hit : Fin (mid+1) := ⟨mid,by omega⟩
    have left : [(mid,false),(tail.val,true)] ∈ stem := by
      apply u.keep
      change [(mid,false),(tail.val,true)] ∈ ext mid a b ++ p.output f
      simp [ext,a]
    have right : [(mid,false),(x.val,false)] ∈ stem := by
      apply u.keep
      change _ ∈ ext mid a b ++ p.output f
      simp [ext,b]
    let clauses : List Clause := (x::xs).map (fun l => [(mid,false),(l.val,false)])
    have localProof (c : Clause) (hc : c ∈ clauses) :
        ∃ h, ∃ v : Trace stem h, c ∈ h ∧ v.cost ≤ 2 := by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hl with rfl | old
      · exact ⟨_,.nil,right,by simp [Trace.cost]⟩
      · let c' : Clause := [(tail.val,true),(mid,false)]
        let reorder : Trace stem (c'::stem) :=
          .weak (b := c') left (by intro k hk; simpa [c',or_comm] using hk) .nil
        have prev : (tail.val,false) :: [(l.val,false)] ∈ c'::stem :=
          reorder.keep _ (inc _ (inv l old))
        let res : Trace (c'::stem) ([(mid,false),(l.val,false)]::c'::stem) :=
          .res (s := true) (List.mem_cons_self ..) prev .nil
        exact ⟨_,reorder.thenDo res,by simp,by simp [Trace.costThen,reorder,res,Trace.cost]⟩
    obtain ⟨out,v,all,vc⟩ := deriveBatch stem clauses 2 localProof
    refine ⟨mid+1,p.thenDo q,hit,by simp; omega,?_,out,go.symm ▸ u.thenDo v,?_,
      (fun l hl => all _ (List.mem_map.mpr ⟨l,hl,rfl⟩)),?_⟩
    · intro rho
      rw [p.evaluateThen]
      change evaluateAnd (p.evaluate rho) mid a b mid = _
      have xeq := p.evaluateBelow rho x.isLt
      simp only [evaluateAnd,a,b,signedValue,if_pos rfl,ev,xeq,List.all_cons]
      generalize rho root.val = k
      generalize rho x.val = e
      generalize xs.all (fun l => !rho l.val) = z
      cases k <;> cases e <;> cases z <;> rfl
    · change RowAndDefined out root.val (x.val :: xs.map Fin.val) mid
      apply RowAndDefined.cons (oldDef.mono (fun c hc => v.keep _ (inc _ hc))) tail.isLt
      apply v.keep
      apply u.keep
      change [(mid,true),(tail.val,false),(x.val,true)] ∈ ext mid a b ++ p.output f
      simp [ext,a,b,flip]
    · have same : (go.symm ▸ u.thenDo v : Trace ((p.thenDo q).output f) out).cost =
          (u.thenDo v).cost := by
        generalize u.thenDo v = tr
        generalize (p.thenDo q).output f = other at go ⊢
        subst other
        rfl
      rw [same,Trace.costThen,uc]
      have hvc : v.cost ≤ 2*(xs.length+1) := by simpa [clauses,Nat.mul_comm 2] using vc
      have expand : (xs.length+1)*(xs.length+1+1) =
          xs.length*(xs.length+1)+2*(xs.length+1) := by
        rw [Nat.mul_add _ _ 1,Nat.add_mul _ 1 _,Nat.one_mul,Nat.mul_one]
        omega
      rw [List.length_cons,expand]
      omega

/-- Build the conjunction of the original selected row constraints and
    derive each projection from its fresh AND definitions. -/
theorem emitRowAnd (terms : List (Fin n)) (root : Fin n) :
    ∃ m, ∃ p : Circuit n m, ∃ hit : Fin m,
      m = n+terms.length ∧
      (∀ v, p.evaluate v hit.val = (v root.val && terms.all (fun l => !v l.val))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ l ∈ terms, [(hit.val,false),(l.val,false)] ∈ g) ∧
        t.cost ≤ terms.length*(terms.length+1) := by
  obtain ⟨m,p,hit,sz,ev,g,t,_,inv,tc⟩ := emitRowAndDefined (f := f) terms root
  exact ⟨m,p,hit,sz,ev,g,t,inv,tc⟩

private theorem guardedAndPositive (guards : Clause) (left row out : Nat)
    (a : (left,true) :: guards ∈ f) (b : (row,false) :: guards ∈ f)
    (defn : [(out,true),(left,false),(row,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, (out,true) :: guards ∈ g ∧ t.cost ≤ 6*guards.length+12 := by
  let target : Clause := (out,true) :: guards
  let ra : Reason f target [] [(left,true)] :=
    ⟨guards,a,fun l h => Or.inl (List.mem_cons_of_mem _ h)⟩
  let rb : Reason f target [(left,true)] [(row,false)] :=
    ⟨guards,b,fun l h => Or.inl (List.mem_cons_of_mem _ h)⟩
  let trail : Trail f target [(row,false),(left,true)] := .push (.push .empty ra) rb
  let denied : Reason f target [(row,false),(left,true)] [] :=
    ⟨[(out,true),(left,false),(row,true)],defn,by
      intro lit h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr (by simp [flip])
      · exact Or.inr (by simp [flip])⟩
  obtain ⟨g,t,hm,hc⟩ := rupResolution trail denied
  have sz : trail.work = 6*guards.length+2 := by
    dsimp [trail,Trail.work,ra,rb]
    omega
  rw [sz] at hc
  exact ⟨g,t,hm,by simpa [denied] using hc⟩

/-- The reverse implication of the same conjunction wire. Each clause
    uses only two propagated literals, regardless of the row count. -/
theorem RowAndDefined.derive (h : RowAndDefined f root xs out) (guards : Clause)
    (one : [(root,true)] ∈ f) (zeros : ∀ w ∈ xs, (w,false) :: guards ∈ f) :
    ∃ g, ∃ t : Trace f g, (out,true) :: guards ∈ g ∧
      t.cost ≤ 1+xs.length*(6*guards.length+12) := by
  induction h with
  | nil =>
    let a := (root,true)::guards
    exact ⟨a::f,.weak (b := a) one (by intro l hl; simpa [a] using Or.inl (List.mem_singleton.mp hl)) .nil,
      List.mem_cons_self ..,by simp [Trace.cost]⟩
  | @cons x tail out xs c _ defn ih =>
    obtain ⟨g,t,positive,tc⟩ := ih (fun w hw => zeros w (List.mem_cons_of_mem _ hw))
    obtain ⟨k,u,hm,uc⟩ := guardedAndPositive guards tail x out positive
      (t.keep _ (zeros x (List.mem_cons_self ..))) (t.keep _ defn)
    refine ⟨k,t.thenDo u,hm,?_⟩
    rw [Trace.costThen,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Carry a guard from prefix zero all the way to prefix r while referring
    to the same canonical wires used by the parity scan. -/
theorem closeSharedContradiction (hit : Nat) (w : Wiring (2*r+1) n)
    (start : [((w (prefixLane r 0 (Nat.zero_le _))).val,false)] ∈ f)
    (finish : [((w (prefixLane r r (Nat.le_refl _))).val,true)] ∈ f)
    (terms : ∀ i : Fin r, [((w (termLane i)).val,false),(hit,false)] ∈ f)
    (steps : ∀ i : Fin r,
      [((w (prefixLane r (i.val+1) i.isLt)).val,false),
       ((w (prefixLane r i.val (Nat.le_of_lt i.isLt))).val,true),((w (termLane i)).val,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(hit,false)] ∈ g ∧ t.cost ≤ 18*r+2 := by
  have derive (i : Nat) (hi : i ≤ r) :
      ∃ g, ∃ t : Trace f g,
        [((w (prefixLane r i hi)).val,false),(hit,false)] ∈ g ∧ t.cost ≤ 18*i+1 := by
    induction i with
    | zero =>
      let c : Clause := [((w (prefixLane r 0 hi)).val,false),(hit,false)]
      exact ⟨c::f,.weak (b := c) start (by intro l h; simp_all [c]) .nil,
        List.mem_cons_self ..,Nat.le_refl _⟩
    | succ i ih =>
      have lt : i < r := hi
      obtain ⟨g,t,prev,tc⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨out,u,current,uc⟩ := guardedXorZero [(hit,false)]
        (w (prefixLane r i (Nat.le_of_lt lt))).val (w (termLane ⟨i,lt⟩)).val
        (w (prefixLane r (i+1) hi)).val prev
        (t.keep _ (terms ⟨i,lt⟩)) (t.keep _ (steps ⟨i,lt⟩))
      refine ⟨out,t.thenDo u,current,?_⟩
      rw [Trace.costThen]
      simp only [List.length_cons,List.length_nil] at uc
      omega
  obtain ⟨g,t,last,tc⟩ := derive r (Nat.le_refl _)
  let close : Trace g ([(hit,false)]::g) := .res (s := true) (t.keep _ finish) last .nil
  refine ⟨_,t.thenDo close,by simp,?_⟩
  rw [Trace.costThen]
  change t.cost+1 ≤ _
  omega

/-- Compile a normalized selected-row contradiction. The only clauses
    required are the two reusable truth-value units. Row relations and
    guarded term facts are generated, not provided as premises. -/
theorem emitSelectedConflict (ws : List Nat) (rows : Fin r → Affine.Equation)
    (bounded : ∀ j ∈ ws, j < n) (lo hi : Fin n)
    (zeroBit : [(lo.val,false)] ∈ f) (oneBit : [(hi.val,true)] ∈ f)
    (one : prefixParity (fun j => (rows j).rhs) r = true)
    (zero : ∀ j : Fin ws.length, prefixParity (fun i => (rows i).bits[j.val]?.getD false) r = false) :
    ∃ m, ∃ p : Circuit n m, ∃ hit : Fin m,
      m = n+ws.length*(5*(2*r+1))+r ∧
      (∀ v, v lo.val = false → v hi.val = true →
        (p.evaluate v hit.val = true ↔ ∀ i, Affine.deficit (rows i) (ws.map v) = false)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        [(hit.val,false)] ∈ g ∧
        t.cost ≤ 8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21)))+r*(r+1)+19*r+2 := by
  let bits := chainBits (fun _ => true) (fun i => (rows i).rhs)
  let seed : Wiring (2*r+1) n := fun i => if bits i then hi else lo
  have unit (i : Fin (2*r+1)) : [((seed i).val,bits i)] ∈ f := by
    unfold seed
    cases e : bits i with
    | false => simpa [e] using zeroBit
    | true => simpa [e] using oneBit
  obtain ⟨mid,p,last,sz,ev,g,t,first,lastUnit,step,tc⟩ :=
    emitSelectedParity ws rows (fun _ => true) true bounded seed unit
      (by simpa using one) (by intro j; simpa using zero j)
  let ts := List.ofFn (fun i : Fin r => last (termLane i))
  have tsMem (i : Fin r) : last (termLane i) ∈ ts := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val,by simp [ts],by simp [ts]⟩
  let root := liftWire' (n := n) (m := mid) (by omega) hi
  obtain ⟨m,q,hit,sz',ev',h,u,terms,uc⟩ := emitRowAnd (f := g) ts root
  have preserve (c : Clause) (hc : c ∈ g) : c ∈ h := u.keep _ (q.keep _ _ hc)
  let w : Wiring (2*r+1) m := fun i => liftWire' (n := mid) (m := m) (by omega) (last i)
  let projections := ts.map (fun l => [(l.val,false),(hit.val,false)])
  obtain ⟨k,flip,flipped,fc⟩ := deriveBatch h projections 1 (by
    intro c hc
    obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hc
    let c : Clause := [(l.val,false),(hit.val,false)]
    exact ⟨c::h,.weak (b := c) (terms l hm)
      (by intro x hx; simpa [c,or_comm] using hx) .nil,List.mem_cons_self ..,Nat.le_refl _⟩)
  have term (i : Fin r) : [((w (termLane i)).val,false),(hit.val,false)] ∈ k :=
    flipped _ (List.mem_map.mpr ⟨_,tsMem i,rfl⟩)
  obtain ⟨final,tail,denied,dc⟩ :=
    closeSharedContradiction hit.val w (flip.keep _ (preserve _ first)) (flip.keep _ (preserve _ lastUnit)) term
      (fun i => flip.keep _ (preserve _ (by simpa [pickedTerm] using step i)))
  let defs := q.output (p.output f)
  let all := p.thenDo q
  have eq : all.output f = defs := p.outputThen q f
  obtain ⟨stem,s,inc,sc⟩ := t.rebase defs (q.keep _)
  obtain ⟨out,z,incl,zc⟩ := (u.thenDo (flip.thenDo tail)).rebase stem (q.outputSub _ _ _ s.keep inc)
  refine ⟨m,all,hit,?_,?_,out,eq.symm ▸ s.thenDo z,incl _ denied,?_⟩
  · rw [show ts.length = r by simp [ts]] at sz'
    omega
  · intro v vl vh
    rw [show all.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v,ev']
    change ((p.evaluate v hi.val && ts.all (fun l => !(p.evaluate v l.val))) = true ↔ _)
    rw [p.evaluateBelow _ hi.isLt,vh,Bool.true_and,List.all_eq_true]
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
    · intro ok i
      have hh := ok _ (tsMem i)
      simpa [termEval] using hh
    · intro ok l hl
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl
      unfold ts at hi he
      rw [List.getElem_ofFn] at he
      rw [←he,termEval,ok]
      rfl
  · have same : (eq.symm ▸ s.thenDo z : Trace (all.output f) out).cost =
          (s.thenDo z).cost := by
        generalize s.thenDo z = tr
        generalize all.output f = other at eq ⊢
        subst other
        rfl
    rw [same,Trace.costThen,sc,zc,Trace.costThen]
    have hlen : ts.length = r := by simp [ts]
    rw [hlen] at uc
    have fc' : flip.cost ≤ r := by simpa [projections,hlen] using fc
    rw [Trace.costThen]
    omega

private def regressionRows (i : Fin 3) : Affine.Equation :=
  if i.val = 0 then ⟨[true],false⟩
  else if i.val = 1 then ⟨[false,true],false⟩
  else ⟨[true,true,false],true⟩

/-- x=0, y=0, x XOR y=1. No pair is already contradictory; the
    shorter and longer coefficient vectors exercise zero padding. -/
example : ∃ m, ∃ p : Circuit 4 m, ∃ hit : Fin m,
    m = 77 ∧ ∃ g, ∃ _ : Trace (p.output [[(0,false)],[(1,true)]]) g,
      [(hit.val,false)] ∈ g := by
  have zero (j : Fin ([2,3] : List Nat).length) :
      prefixParity (fun i => (regressionRows i).bits[j.val]?.getD false) 3 = false := by
    change Fin 2 at j
    have h : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    rcases h with h | h
    · have eq : j = 0 := Fin.ext h
      subst j; decide
    · have eq : j = 1 := Fin.ext h
      subst j; decide
  obtain ⟨m,p,hit,sz,_,g,t,denied,_⟩ :=
    emitSelectedConflict (n := 4) (f := [[(0,false)],[(1,true)]])
      [2,3] regressionRows (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> decide)
      0 1 (by decide) (by decide) (by decide) zero
  exact ⟨m,p,hit,by simpa using sz,g,t,denied⟩

end HittingXor.ER
