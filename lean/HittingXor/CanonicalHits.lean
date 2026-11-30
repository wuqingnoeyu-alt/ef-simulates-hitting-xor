import HittingXor.MultiWitness
import HittingXor.RowMasks
import HittingXor.TraceArena

namespace HittingXor.ER

private def up (h : n ≤ m) (x : Fin n) : Fin m :=
  ⟨x.val,Nat.lt_of_lt_of_le x.isLt h⟩

/-- Allocate one output per specified flat, exactly once even when
    another flat or a later witness references the same original rows. -/
theorem emitHitFamilyDefined (rs : Fin k → List (Fin n)) (truth : Fin n) (cap : Nat)
    (bound : ∀ i, (rs i).length ≤ cap) :
    ∃ m, ∃ p : Circuit n m, ∃ hits : Wiring k m,
      n ≤ m ∧ m ≤ n+k*cap ∧
      (∀ v i, p.evaluate v (hits i).val = (v truth.val && (rs i).all (fun w => !v w.val))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ i, RowAndDefined g truth.val ((rs i).map Fin.val) (hits i).val) ∧
        (∀ i l, l ∈ rs i → [((hits i).val,false),(l.val,false)] ∈ g) ∧
        t.cost ≤ k*(cap*(cap+1)) := by
  induction k generalizing n f with
  | zero =>
    exact ⟨n,.stop,Fin.elim0,by omega,by omega,fun _ i => i.elim0,_,
      .nil,fun i => i.elim0,fun i => i.elim0,by simp [Trace.cost]⟩
  | succ k ih =>
    obtain ⟨m1,p,hit,sz,ev,g,t,pDef,pr,tc⟩ := emitRowAndDefined (f := f) (rs 0) truth
    have pLe : n ≤ m1 := by omega
    let rest : Fin k → List (Fin m1) := fun i => (rs i.succ).map (up pLe)
    obtain ⟨m,q,tail,le,sz',ev',h,u,qDef,pr',uc⟩ := ih rest (up pLe truth)
      (fun i => by simpa [rest] using bound i.succ)
    let hits : Wiring (k+1) m := Fin.cases (up le hit) tail
    let defs := q.output (p.output f)
    let seq := p.thenDo q
    have eq : seq.output f = defs := p.outputThen q f
    obtain ⟨stem,s,inc,sc⟩ := t.rebase defs (q.keep _)
    obtain ⟨out,z,keep,zc⟩ := u.rebase stem (q.outputSub _ _ _ s.keep inc)
    refine ⟨m,seq,hits,by omega,?_,?_,out,eq.symm ▸ s.thenDo z,?_,?_,?_⟩
    · have := bound 0
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · intro v i
      rw [show seq.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [hits,Fin.cases_zero]
        change q.evaluate (p.evaluate v) hit.val = _
        rw [q.evaluateBelow _ hit.isLt,ev]
      · simp only [hits,Fin.cases_succ,ev',rest,List.all_map]
        change (p.evaluate v truth.val && (rs j.succ).all
          ((fun l : Fin m1 => !p.evaluate v l.val) ∘ up pLe)) = _
        rw [p.evaluateBelow _ truth.isLt]
        have e : ((fun l : Fin m1 => !p.evaluate v l.val) ∘ up pLe) = fun l : Fin n => !v l.val := by
          funext l
          change (!(p.evaluate v l.val)) = (!v l.val)
          rw [p.evaluateBelow _ l.isLt]
        rw [e]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact pDef.mono (fun c hc => z.keep _ (inc _ hc))
      · have hh := (qDef j).mono keep
        simpa [hits,rest,up,List.map_map,Function.comp_def] using hh
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro l hl
        exact z.keep _ (inc _ (pr l hl))
      · intro l hl
        exact keep _ (pr' j (up pLe l) (List.mem_map.mpr ⟨l,hl,rfl⟩))
    · have same : (eq.symm ▸ s.thenDo z : Trace (seq.output f) out).cost = (s.thenDo z).cost := by
        generalize s.thenDo z = tr
        generalize seq.output f = other at eq ⊢
        subst other
        rfl
      rw [same,Trace.costThen,sc,zc,Nat.add_mul,Nat.one_mul]
      have cap0 := bound 0
      have ht := Nat.mul_le_mul cap0 (Nat.add_le_add_right cap0 1)
      omega

/-- Allocate one output per specified flat, exactly once even when
    another flat or a later witness references the same original rows. -/
theorem emitHitFamily (rs : Fin k → List (Fin n)) (truth : Fin n) (cap : Nat)
    (bound : ∀ i, (rs i).length ≤ cap) :
    ∃ m, ∃ p : Circuit n m, ∃ hits : Wiring k m,
      n ≤ m ∧ m ≤ n+k*cap ∧
      (∀ v i, p.evaluate v (hits i).val = (v truth.val && (rs i).all (fun w => !v w.val))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ i l, l ∈ rs i → [((hits i).val,false),(l.val,false)] ∈ g) ∧
        t.cost ≤ k*(cap*(cap+1)) := by
  obtain ⟨m,p,hits,lo,hi,ev,g,t,_,proof,cost⟩ := emitHitFamilyDefined (f := f) rs truth cap bound
  exact ⟨m,p,hits,lo,hi,ev,g,t,proof,cost⟩

def addressedFlat (rows : Fin r → Affine.Equation) (indices : List (Fin r)) : Affine.System :=
  indices.map rows

/-- A witness picked in global row order. Rows outside the two original
    flats are algebraic zero padding; none of those rows is selected or
    used as a logical premise, even though its canonical lane exists. -/
theorem sharedPairSelector (rows : Fin r → Affine.Equation) (a b : List (Fin r)) (width : Nat)
    (apart : Affine.Apart width (addressedFlat rows a) (addressedFlat rows b)) :
    ∃ choose : Fin r → Bool,
      (∀ i, choose i = true → i ∈ a ∨ i ∈ b) ∧
      prefixParity (fun i => choose i && (rows i).rhs) r = true ∧
      (∀ d : Fin width, prefixParity (fun i => choose i && (rows i).bits[d.val]?.getD false) r = false) := by
  let scope : Fin r → Bool := fun i => a.contains i || b.contains i
  let masked : Affine.System := List.ofFn (fun i => if scope i then rows i else ⟨[],false⟩)
  have length : masked.length = r := by simp [masked]
  have noHit : Affine.Apart width masked [] := by
    intro x size h
    have holdsGroup (l : List (Fin r)) (sub : ∀ i ∈ l, scope i = true) :
        Affine.holds (addressedFlat rows l) x = true := by
      apply List.all_eq_true.mpr
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      apply List.all_eq_true.mp h
      apply List.mem_iff_getElem.mpr
      refine ⟨i.val,by simp [length,i.isLt],?_⟩
      unfold masked
      rw [List.getElem_ofFn]
      simp [sub i hi]
    have ha := holdsGroup a (fun i h => by simp [scope,h])
    have hb := holdsGroup b (fun i h => by simp [scope,h])
    have hfalse := apart x size ha
    rw [hb] at hfalse
    contradiction
  obtain ⟨picks,plen,pos,neg⟩ := Affine.normalizedDisjointWitness width masked [] noHit
  let choose : Fin r → Bool := fun i => picks[i.val]?.getD false && scope i
  have picked (i : Fin r) (hi : choose i = true) : i ∈ a ∨ i ∈ b := by
    simpa [scope] using (Bool.and_eq_true_iff.mp hi).2
  have normalize (value : Affine.Equation → Bool) (z : value ⟨[],false⟩ = false)
      (add : ∀ a b, value (Affine.addEquations a b) = xor (value a) (value b)) :
      prefixParity (fun i => choose i && value (rows i)) r =
        value (Affine.combineRows masked picks) := by
    have bridge (k : Nat) (h : masked.length = k) :
        prefixParity (fun i : Fin k => picks[i.val]?.getD false &&
          value (masked.get ⟨i.val,by rw [h]; exact i.isLt⟩)) k =
            value (Affine.combineRows masked picks) := by
      subst k
      apply prefixMasked
      · simpa using plen
      · exact z
      · exact add
    have e : (fun i : Fin r => choose i && value (rows i)) =
        (fun i : Fin r => picks[i.val]?.getD false &&
          value (masked.get ⟨i.val,by rw [length]; exact i.isLt⟩)) := by
      funext i
      have m : masked.get ⟨i.val,by rw [length]; exact i.isLt⟩ =
          if scope i then rows i else ⟨[],false⟩ := by
        rw [List.get_eq_getElem]
        unfold masked
        rw [List.getElem_ofFn]
      rw [m]
      cases h : scope i <;> simp [choose,h,z]
    rw [e]
    exact bridge r length
  refine ⟨choose,picked,?_,?_⟩
  · have h := normalize (fun e => e.rhs) rfl (fun x y => by
      change Affine.bx x.rhs y.rhs = xor x.rhs y.rhs
      cases x.rhs <;> cases y.rhs <;> rfl)
    rw [h]
    simpa using pos
  · intro i
    have h := normalize (fun e => e.bits[i.val]?.getD false)
      (by cases i.val <;> rfl) (fun x y => bitAdd x.bits y.bits i.val)
    rw [h]
    apply getDefaultZero _ width _ i.isLt
    simpa using neg

private theorem emitJobExclusion (w : Wiring (r+q*(r+1)) n)
    (choose : Fin q → Fin r → Bool) (j : Fin q) (a b : List (Fin r)) (left right : Lit)
    (facts : MultiFacts f w choose (fun _ => true) j)
    (support : ∀ i, choose j i = true → i ∈ a ∨ i ∈ b)
    (pa : ∀ i ∈ a, [left,((w (sharedTerm q i)).val,false)] ∈ f)
    (pb : ∀ i ∈ b, [right,((w (sharedTerm q i)).val,false)] ∈ f ∨
      [((w (sharedTerm q i)).val,false),right] ∈ f) :
    ∃ g, ∃ t : Trace f g, [left,right] ∈ g ∧ t.cost ≤ 25*r+2 := by
  let localW : Wiring (2*r+1) n := fun i => w (sharedLane j i)
  let guard : Clause := [left,right]
  let picks := (List.ofFn fun i : Fin r => i).filter (choose j)
  let cs : List Clause := picks.map (fun i => ((localW (termLane i)).val,false)::guard)
  obtain ⟨stem,t,haveAll,tc⟩ := deriveBatch f cs 1 (by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    let c : Clause := ((localW (termLane i)).val,false)::guard
    have one : [left,((localW (termLane i)).val,false)] ∈ f ∨
        [right,((localW (termLane i)).val,false)] ∈ f ∨
        [((localW (termLane i)).val,false),right] ∈ f := by
      have eq : (localW (termLane i)).val = (w (sharedTerm q i)).val := by
        simp [localW]
      rw [eq]
      rcases support i (List.mem_filter.mp hi).2 with ha | hb
      · exact Or.inl (pa i ha)
      · exact Or.inr (pb i hb)

    have weaken (cl : Clause) (hp : cl ∈ f) (sub : ∀ x ∈ cl, x ∈ c) :
        ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 1 := by
      let t : Trace f (c::f) := .weak (b := c) hp sub .nil
      exact ⟨c::f,t,List.mem_cons_self ..,Nat.le_refl 1⟩
    rcases one with ha | hb | hh
    · exact weaken _ ha (by
        intro x hx
        simp only [c,guard,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
        exact hx.elim (fun hl => Or.inr (Or.inl hl)) Or.inl)
    · exact weaken _ hb (by
        intro x hx
        simp only [c,guard,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
        exact hx.elim (fun hl => Or.inr (Or.inr hl)) Or.inl)
    · exact weaken _ hh (by
        intro x hx
        simp only [c,guard,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
        exact hx.elim Or.inl (fun hl => Or.inr (Or.inr hl))))
  have terms (i : Fin r) (hi : choose j i = true) :
      ((localW (termLane i)).val,false)::guard ∈ stem := by
    apply haveAll
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨?_,hi⟩,rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩
  obtain ⟨out,s,endZ,sc⟩ := propagateSelectedZero guard localW (choose j)
    (t.keep _ facts.1) terms (fun i => t.keep _ (facts.2.2 i))
  let finish : Trace out (guard::out) := .res (s := true) (s.keep _ (t.keep _ facts.2.1)) endZ .nil
  refine ⟨_,t.thenDo (s.thenDo finish),List.mem_cons_self ..,?_⟩
  have length : cs.length ≤ r := by
    simp only [cs,picks,List.length_map,← List.length_ofFn (fun i : Fin r => i)]
    exact List.length_filter_le _ _
  rw [Trace.costThen,Trace.costThen]
  change t.cost+(s.cost+1) ≤ _
  have glen : guard.length = 2 := rfl
  rw [glen] at sc
  omega

/-- Compile all requested pairs together. Each complete original flat
    receives one hit wire regardless of the number of pairs using it. -/
structure AtomicRow (r : Nat) where
  row : Fin r
  input : Nat
  sign : Bool

def AtomicRow.tracker (a : AtomicRow r) (q : Nat) : AtomTrack (r+q*(r+1)) :=
  ⟨sharedTerm q a.row,a.input,a.sign⟩

def targetRows (groups : Fin k → List (Fin r)) (atoms : Fin t → AtomicRow r) :
    Fin k ⊕ Fin t → List (Fin r)
  | .inl i => groups i
  | .inr a => [(atoms a).row]

def targetDenial (hits : Wiring k n) (atoms : Fin t → AtomicRow r) : Fin k ⊕ Fin t → Lit
  | .inl i => ((hits i).val,false)
  | .inr a => ((atoms a).input,!(atoms a).sign)

private theorem singleInputScan (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (a : AtomicRow r)
    (masked : ∀ j : Fin ws.length, (rows a.row).bits[j.val]?.getD false = (ws[j.val] == a.input))
    (once : (ws.filter (fun x => x == a.input)).length = 1) :
    (a.tracker q).scan false (multiCoords ws rows choose) = true := by
  let xs := multiCoords ws rows choose
  let track := a.tracker q
  have projection : xs.map (fun x => x.2 track.lane) = ws.map (fun x => x == a.input) := by
    unfold xs multiCoords
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_map]
    have hi : i < ws.length := by simpa using h₂
    simpa [track,AtomicRow.tracker] using masked ⟨i,hi⟩
  have filterLength {α : Type} (l : List α) (p : α → Bool) :
      (l.filter p).length = ((l.map p).filter id).length := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp [h,ih]
  have count : (xs.filter (fun x => x.2 track.lane)).length = 1 := by
    rw [filterLength,projection,← filterLength]
    exact once
  exact track.scanOnce xs false count

theorem emitCanonicalTargets (ws : List Nat) (rows : Fin r → Affine.Equation)
    (groups : Fin k → List (Fin r)) (atoms : Fin b → AtomicRow r)
    (pairs : Fin q → Fin k × (Fin k ⊕ Fin b))
    (apart : ∀ j, Affine.Apart ws.length
      (addressedFlat rows (groups (pairs j).1)) (addressedFlat rows (targetRows groups atoms (pairs j).2)))
    (atomBound : ∀ a, (atoms a).input < n)
    (atomRhs : ∀ a, (rows (atoms a).row).rhs = (atoms a).sign)
    (atomMask : ∀ a, ∀ j : Fin ws.length,
      (rows (atoms a).row).bits[j.val]?.getD false = (ws[j.val] == (atoms a).input))
    (atomOnce : ∀ a, (ws.filter (fun x => x == (atoms a).input)).length = 1)
    (cap : Nat) (groupBound : ∀ i, (groups i).length ≤ cap)
    (bounded : ∀ j ∈ ws, j < n) (hf : Bounded n f) :
    let lanes := r+q*(r+1)
    let rules := q*(r+2)
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hits : Wiring k m,
      m ≤ n+2+ws.length*(5*lanes)+k*cap ∧
      (∀ v, v n = true → v (n+1) = false → ∀ i,
        p.evaluate v (hits i).val = Affine.holds (addressedFlat rows (groups i)) (ws.map v)) ∧
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ [(n,true)] ∈ g ∧ [(n+1,false)] ∈ g ∧
        (∀ i, RowMask g (n+2) m ws (addressedFlat rows (groups i)) n (n+1) (hits i).val) ∧
        (∀ j, [((hits (pairs j).1).val,false),targetDenial hits atoms (pairs j).2] ∈ g) ∧
        e.cost ≤ 4+(ws.length*(5*lanes)+k*cap)+
          (8*rules+2*b+ws.length*(rules*(128*(35*lanes+21))+b*(8*(35*lanes+18)))+k*(cap*(cap+1))+q*(25*r+2)) := by
  classical
  dsimp only
  let lanes := r+q*(r+1)
  let rules := q*(r+2)
  let witness := fun j => sharedPairSelector rows (groups (pairs j).1) (targetRows groups atoms (pairs j).2)
    ws.length (apart j)
  let choose : Fin q → Fin r → Bool := fun j => Classical.choose (witness j)
  have spec (j : Fin q) := Classical.choose_spec (witness j)
  obtain ⟨head,baseProof,arena,truthUnit,falseUnit,headCost⟩ := emitBooleanSeeds n hf
  let bits := multiBits choose (fun i => (rows i).rhs)
  let truth : Fin (n+2) := ⟨n,by omega⟩
  let falsity : Fin (n+2) := ⟨n+1,by omega⟩
  let seed : Wiring lanes (n+2) := fun i => if bits i then truth else falsity
  have unit (i : Fin lanes) : [((seed i).val,bits i)] ∈ head := by
    unfold seed
    cases e : bits i with
    | false => simpa [e,falsity] using falseUnit
    | true => simpa [e,truth] using truthUnit

  let tracks := List.ofFn (fun a => (atoms a).tracker q)
  have trackMem (a : Fin b) : (atoms a).tracker q ∈ tracks :=
    List.mem_iff_getElem.mpr ⟨a.val,by simp [tracks],by simp [tracks]⟩
  have trackCases (t : AtomTrack lanes) (h : t ∈ tracks) : ∃ a : Fin b, t = (atoms a).tracker q := by
    obtain ⟨a,ha,e⟩ := List.mem_iff_getElem.mp h
    unfold tracks at ha e
    rw [List.getElem_ofFn] at e
    exact ⟨_,e.symm⟩
  obtain ⟨mid,p,last,sz,ev,frames,g,t,facts,tracked,tc⟩ :=
    emitMultiParityTracked ws rows choose (fun _ => true)
      (fun j hj => by have := bounded j hj; omega) seed unit
      (fun j => (spec j).2.1) (fun d j => (spec j).2.2 d) tracks
      (by intro a h; obtain ⟨i,rfl⟩ := trackCases a h; have := atomBound i
          change (atoms i).input < n+2; omega)
      (by intro a h; obtain ⟨i,rfl⟩ := trackCases a h
          simpa [AtomicRow.tracker] using atomRhs i)
      (by intro j a h hh; obtain ⟨i,rfl⟩ := trackCases a h
          simpa [AtomicRow.tracker,atomMask i j] using hh)
  let terms : Fin k → List (Fin mid) := fun i => (groups i).map (fun j => last (sharedTerm q j))
  let root := up (show n+2 ≤ mid by omega) truth
  obtain ⟨m,s,hits,midLe,sz',sem,h,u,andDefs,proj,uc⟩ :=
    emitHitFamilyDefined (f := g) terms root cap (fun i => by simpa [terms] using groupBound i)
  let w : Wiring lanes m := fun j => up midLe (last j)
  let clause := fun j : Fin q => [((hits (pairs j).1).val,false),targetDenial hits atoms (pairs j).2]
  let clauses := List.ofFn clause
  have keep (c : Clause) (hc : c ∈ g) : c ∈ h := u.keep _ (s.keep _ _ hc)
  have projected (i : Fin k) (j : Fin r) (hj : j ∈ groups i) :
      [((hits i).val,false),((w (sharedTerm q j)).val,false)] ∈ h :=
    proj i (last (sharedTerm q j)) (List.mem_map.mpr ⟨j,hj,rfl⟩)

  have projAtom (a : Fin b) :
      [((w (sharedTerm q (atoms a).row)).val,false),((atoms a).input,!(atoms a).sign)] ∈ h := by
    have old := tracked _ (trackMem a) (atoms a).sign
    rw [singleInputScan ws rows choose (atoms a) (atomMask a) (atomOnce a)] at old
    have hp := keep _ old
    unfold AtomTrack.clause AtomicRow.tracker at hp
    generalize hs : (atoms a).sign = bit at hp ⊢
    cases bit <;> simpa [w,up,hs] using hp
  have targetProj (d : Fin k ⊕ Fin b) (i : Fin r) (hi : i ∈ targetRows groups atoms d) :
      [targetDenial hits atoms d,((w (sharedTerm q i)).val,false)] ∈ h ∨
      [((w (sharedTerm q i)).val,false),targetDenial hits atoms d] ∈ h := by
    cases d with
    | inl a => exact Or.inl (projected a i hi)
    | inr a =>
      obtain rfl := List.mem_singleton.mp hi
      exact Or.inr (projAtom a)
  have facts' (j : Fin q) : MultiFacts h w choose (fun _ => true) j :=
    ⟨keep _ (facts j).1,keep _ (facts j).2.1,fun i => keep _ ((facts j).2.2 i)⟩
  obtain ⟨done,v,haveAll,vc⟩ := deriveBatch h clauses (25*r+2) (by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    unfold clauses
    -- Both the returned clause and the guard name the shared hit IDs.
    rw [List.getElem_ofFn]
    let job : Fin q := ⟨j,by simpa [clauses] using hj⟩
    exact emitJobExclusion w choose job (groups (pairs job).1) (targetRows groups atoms (pairs job).2)
      ((hits (pairs job).1).val,false) (targetDenial hits atoms (pairs job).2)
      (facts' _) (spec _).1 (projected _) (targetProj _))
  let all := p.thenDo s
  let defs := s.output (p.output head)
  have eq : all.output head = defs := p.outputThen s head
  obtain ⟨stem,e,inc,ec⟩ := t.rebase defs (s.keep _)
  obtain ⟨out,z,finish,zc⟩ := (u.thenDo v).rebase stem (s.outputSub _ _ _ e.keep inc)
  let emitted : Trace (all.output head) out := eq.symm ▸ e.thenDo z
  obtain ⟨safe,finalTrace,bSafe,fCost,keepSafe⟩ := emitted.keepArena (all.outputBound arena)
  let tail : Emission head safe := (all.emit arena).append (.batch finalTrace .nil)
  refine ⟨m,all,hits,?_,?_,safe,baseProof.append tail,bSafe,tail.keep _ truthUnit,
    tail.keep _ falseUnit,?_,?_,?_⟩
  · calc
      m ≤ mid+k*cap := sz'
      _ = _ := by rw [sz]
  · intro v one zero i
    rw [show all.evaluate v = s.evaluate (p.evaluate v) from p.evaluateThen s v,sem]
    have rootEval : p.evaluate v root.val = true := by
      change p.evaluate v n = true
      rw [p.evaluateBelow _ truth.isLt,one]
    rw [rootEval,Bool.true_and]
    unfold addressedFlat Affine.holds
    rw [show terms i = _ from rfl,List.all_map,List.all_map]
    congr 1
    funext j
    change (!(p.evaluate v (last (sharedTerm q j)).val)) = Affine.ok (rows j) (ws.map v)
    rw [ev,multiTermScan]
    have bit : v (seed (sharedTerm q j)).val = (rows j).rhs := by
      simp only [seed,bits,multiBitsTerm]
      cases h : (rows j).rhs <;> simp [h,truth,falsity,one,zero]
    rw [bit]
    unfold Affine.ok Affine.deficit Affine.bx
    generalize Affine.dot (rows j).bits (ws.map v) = x
    generalize (rows j).rhs = y
    cases x <;> cases y <;> rfl
  · intro i
    let selected := addressedFlat rows (groups i)
    let entry (j : Fin selected.length) : Fin r :=
      (groups i)[j.val]'(by simpa [selected,addressedFlat] using j.isLt)
    let ids (j : Fin selected.length) := (last (sharedTerm q (entry j))).val
    have le : n+2 ≤ mid := by omega
    have range (j : Fin selected.length) : ids j < m :=
      Nat.lt_of_lt_of_le (last _).isLt midLe
    have allGates : ∀ c ∈ p.output [], c ∈ safe := by
      intro c hc
      apply finalTrace.keep
      rw [eq]
      exact s.keep _ _ (p.outputMonotone (by simp) _ hc)
    have fromHits : ∀ c ∈ h, (∀ l ∈ c, l.1 < m) → c ∈ safe :=
      fun c hc small => keepSafe _ (finish _ (v.keep _ hc)) small
    have termsEq : (terms i).map Fin.val = List.ofFn ids := by
      apply List.ext_getElem (by simp [terms,selected,addressedFlat])
      intro j hj hk
      simp [terms,ids,entry,List.getElem_ofFn]
    refine ⟨⟨ids,range,?_,?_,?_⟩⟩
    · intro j
      have hp := frames (entry j)
      have equation : rows (entry j) = selected[j.val] := by simp [entry,selected,addressedFlat]
      have pin : (seed (sharedTerm q (entry j))).val =
          rowSeed n (n+1) (rows (entry j)) := by
        simp only [seed,bits,multiBitsTerm,rowSeed]
        cases (rows (entry j)).rhs <;> rfl
      rw [pin,equation] at hp
      exact hp.transport allGates (Nat.le_refl _) midLe
    · rw [← termsEq]
      exact (andDefs i).keepArena fromHits (by
        intro a ha
        obtain ⟨wire,_,rfl⟩ := List.mem_map.mp ha
        exact Nat.lt_of_lt_of_le wire.isLt midLe) (hits i).isLt
    · intro j
      have enMem : entry j ∈ groups i := List.getElem_mem _
      have cl := projected i (entry j) enMem
      apply fromHits _ cl
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl
      · exact (hits i).isLt
      · exact range j
  · intro j
    have hc : clause j ∈ out :=
      finish _ (haveAll (clause j) (List.mem_iff_getElem.mpr ⟨j.val,by simp [clauses],by simp [clauses]⟩))
    apply keepSafe _ hc
    intro l hl
    simp only [clause,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact (hits (pairs j).1).isLt
    · cases h : (pairs j).2 with
      | inl ix => exact (hits ix).isLt
      | inr ix =>
        change (atoms ix).input < m
        have p0 := atomBound ix
        omega
  · have pc := all.emitCost arena
    have cost : emitted.cost = e.cost+z.cost := by
      unfold emitted
      have castCost (x y : Cnf) (h : x = y) (t : Trace y out) :
          (h.symm ▸ t : Trace x out).cost = t.cost := by
        cases h
        rfl
      rw [castCost _ _ eq,Trace.costThen]
    have cl := show clauses.length = q from by simp [clauses]
    rw [cl] at vc
    have trlen : tracks.length = b := by simp [tracks]
    rw [trlen] at tc
    rw [Emission.costAppend,headCost]
    change 4+((all.emit arena).append (.batch finalTrace .nil)).cost ≤ _
    rw [Emission.costAppend]
    change 4+((all.emit arena).cost+(finalTrace.cost+0)) ≤ _
    rw [fCost,cost,ec,zc,Trace.costThen]
    change _ ≤ 4+(ws.length*(5*lanes)+k*cap)+
      (8*rules+2*b+ws.length*(rules*(128*(35*lanes+21))+b*(8*(35*lanes+18)))+k*(cap*(cap+1))+q*(25*r+2))
    dsimp only [lanes,rules]
    omega

theorem emitCanonicalExclusions (ws : List Nat) (rows : Fin r → Affine.Equation)
    (groups : Fin k → List (Fin r)) (pairs : Fin q → Fin k × Fin k)
    (apart : ∀ j, Affine.Apart ws.length
      (addressedFlat rows (groups (pairs j).1)) (addressedFlat rows (groups (pairs j).2)))
    (cap : Nat) (groupBound : ∀ i, (groups i).length ≤ cap)
    (bounded : ∀ j ∈ ws, j < n) (hf : Bounded n f) :
    let lanes := r+q*(r+1)
    let rules := q*(r+2)
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hits : Wiring k m,
      m ≤ n+2+ws.length*(5*lanes)+k*cap ∧
      (∀ v, v n = true → v (n+1) = false → ∀ i,
        p.evaluate v (hits i).val = Affine.holds (addressedFlat rows (groups i)) (ws.map v)) ∧
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ [(n,true)] ∈ g ∧ [(n+1,false)] ∈ g ∧
        (∀ i, RowMask g (n+2) m ws (addressedFlat rows (groups i)) n (n+1) (hits i).val) ∧
        (∀ j, [((hits (pairs j).1).val,false),((hits (pairs j).2).val,false)] ∈ g) ∧
        e.cost ≤ 4+(ws.length*(5*lanes)+k*cap)+
          (8*rules+ws.length*(rules*(128*(35*lanes+21)))+k*(cap*(cap+1))+q*(25*r+2)) := by
  let targets : Fin q → Fin k × (Fin k ⊕ Fin 0) := fun j => ((pairs j).1,.inl (pairs j).2)
  obtain ⟨m,p,hits,sz,sem,g,e,range,one,zero,rowsOK,proof,cost⟩ :=
    emitCanonicalTargets ws rows groups Fin.elim0 targets apart (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) cap groupBound bounded hf
  exact ⟨m,p,hits,sz,sem,g,e,range,one,zero,rowsOK,proof,by simpa using cost⟩

def rectangleCap (flats : List Affine.System) : Nat :=
  flats.foldr (fun flat k => max flat.length k) 1

private theorem rectangleCapPos (flats : List Affine.System) : 0 < rectangleCap flats := by
  induction flats with
  | nil => decide
  | cons a fs ih =>
    change 0 < max a.length (rectangleCap fs)
    exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

theorem rectangleCapBound (flats : List Affine.System) (rs : Affine.System) (h : rs ∈ flats) :
    rs.length ≤ rectangleCap flats := by
  induction flats with
  | nil => simp at h
  | cons a fs ih =>
    change rs.length ≤ max a.length (rectangleCap fs)
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

def flatRowIndex (flats : List Affine.System) (i : Fin flats.length)
    (j : Fin flats[i.val].length) : Fin (flats.length*rectangleCap flats) :=
  ⟨rectangleCap flats*i.val+j.val,by
    have hi := Nat.mul_le_mul_left (rectangleCap flats) (Nat.succ_le_of_lt i.isLt)
    have hj := Nat.lt_of_lt_of_le j.isLt
      (rectangleCapBound flats _ (List.getElem_mem i.isLt))
    change rectangleCap flats*(i.val+1) ≤ rectangleCap flats*flats.length at hi
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (rectangleCap flats) flats.length] at hi
    omega⟩

def rectangleRows (flats : List Affine.System) (j : Fin (flats.length*rectangleCap flats)) :
    Affine.Equation :=
  let c := rectangleCap flats
  let i := j.val/c
  let hi := (Nat.div_lt_iff_lt_mul (rectangleCapPos flats)).2 j.isLt
  (flats[i]'hi)[j.val%c]?.getD ⟨[],false⟩

theorem rectangleRead (flats : List Affine.System) (i : Fin flats.length)
    (j : Fin flats[i.val].length) :
    rectangleRows flats (flatRowIndex flats i j) = flats[i.val][j.val] := by
  let c := rectangleCap flats
  have hc : 0 < c := rectangleCapPos flats
  have hj : j.val < c := Nat.lt_of_lt_of_le j.isLt
    (rectangleCapBound flats _ (List.getElem_mem i.isLt))
  have hd : (c*i.val+j.val)/c = i.val := by
    rw [Nat.mul_add_div hc,Nat.div_eq_of_lt hj,Nat.add_zero]
  have hm : (c*i.val+j.val)%c = j.val := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have atRow : flats.get ⟨(c*i.val+j.val)/c,by
      apply (Nat.div_lt_iff_lt_mul hc).2
      exact (flatRowIndex flats i j).isLt⟩ = flats[i.val] := by
    have eq : (⟨(c*i.val+j.val)/c,by
      apply (Nat.div_lt_iff_lt_mul hc).2
      exact (flatRowIndex flats i j).isLt⟩ : Fin flats.length) = i := Fin.ext hd
    rw [eq,List.get_eq_getElem]
  change (flats[(c*i.val+j.val)/c])[(c*i.val+j.val)%c]?.getD ⟨[],false⟩ = _
  rw [show flats[(c*i.val+j.val)/c] = flats[i.val] from atRow,hm]
  simp [j.isLt]

def rectangleGroup (flats : List Affine.System) (i : Fin flats.length) :
    List (Fin (flats.length*rectangleCap flats)) :=
  List.ofFn (flatRowIndex flats i)

theorem rectangleSource (flats : List Affine.System) (i : Fin flats.length) :
    addressedFlat (rectangleRows flats) (rectangleGroup flats i) = flats[i.val] := by
  unfold addressedFlat rectangleGroup
  apply List.ext_getElem (by simp)
  intro j hl hr
  rw [List.getElem_map,List.getElem_ofFn]
  exact rectangleRead flats i ⟨j,hr⟩

def flatPairs (k : Nat) : List (Fin k × Fin k) :=
  (List.ofFn fun i : Fin k => i).flatMap (fun i =>
    ((List.ofFn fun j : Fin k => j).filter (fun j => i.val < j.val)).map (Prod.mk i))

theorem memFlatPairs (i j : Fin k) :
    (i,j) ∈ flatPairs k ↔ i.val < j.val := by
  have all (i : Fin k) : i ∈ List.ofFn (fun j : Fin k => j) :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp ha
    cases e
    exact of_decide_eq_true (List.mem_filter.mp hb).2
  · intro h
    exact List.mem_flatMap.mpr ⟨i,all i,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨all j,decide_eq_true h⟩,rfl⟩⟩

theorem flatPairsLength (k : Nat) : (flatPairs k).length ≤ k*k := by
  unfold flatPairs
  let list := List.ofFn (fun i : Fin k => i)
  have len : list.length = k := by simp [list]
  have bound (l : List (Fin k)) :
      (l.flatMap (fun i =>
        ((list.filter (fun j => i.val < j.val)).map (Prod.mk i)))).length ≤ l.length*k := by
    induction l with
    | nil => simp
    | cons i is ih =>
      have h := List.length_filter_le (fun j : Fin k => i.val < j.val) list
      rw [len] at h
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,
        Nat.one_mul]
      omega
  simpa [list,len] using bound list

/-- From an ordinary list of affine flats, compile every disjointness
    clause on the one canonical input-indexed vector of membership wires. -/
theorem emitAllFlatExclusions (ws : List Nat) (flats : List Affine.System)
    (apart : flats.Pairwise (Affine.Apart ws.length))
    (bounded : ∀ j ∈ ws, j < n) (hf : Bounded n f) :
    let cap := rectangleCap flats
    let k := flats.length
    let q := (flatPairs k).length
    let r := k*cap
    let lanes := r+q*(r+1)
    let rules := q*(r+2)
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hits : Wiring k m,
      m ≤ n+2+ws.length*(5*lanes)+k*cap ∧
      (∀ v, v n = true → v (n+1) = false → ∀ i : Fin k,
        p.evaluate v (hits i).val = Affine.holds flats[i.val] (ws.map v)) ∧
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ [(n,true)] ∈ g ∧ [(n+1,false)] ∈ g ∧
        (∀ i : Fin k, RowMask g (n+2) m ws flats[i.val] n (n+1) (hits i).val) ∧
        (∀ i j : Fin k, i.val < j.val → [((hits i).val,false),((hits j).val,false)] ∈ g) ∧
        e.cost ≤ 4+(ws.length*(5*lanes)+k*cap)+
          (8*rules+ws.length*(rules*(128*(35*lanes+21)))+k*(cap*(cap+1))+q*(25*r+2)) := by
  dsimp only
  let pairs := flatPairs flats.length
  let pairAt := fun i : Fin pairs.length => pairs[i.val]
  have apart' (i : Fin pairs.length) :
      Affine.Apart ws.length
        (addressedFlat (rectangleRows flats) (rectangleGroup flats (pairAt i).1))
        (addressedFlat (rectangleRows flats) (rectangleGroup flats (pairAt i).2)) := by
    rw [rectangleSource,rectangleSource]
    apply (List.pairwise_iff_getElem.mp apart)
    have mem : pairAt i ∈ flatPairs flats.length := List.getElem_mem i.isLt
    exact (memFlatPairs _ _).mp mem
  have cap (i : Fin flats.length) : (rectangleGroup flats i).length ≤ rectangleCap flats := by
    simp only [rectangleGroup,List.length_ofFn]
    exact rectangleCapBound flats _ (List.getElem_mem i.isLt)
  obtain ⟨m,p,hits,sz,ev,g,e,range,one,zero,rowsOK,proof,cost⟩ := emitCanonicalExclusions ws (rectangleRows flats)
    (rectangleGroup flats) pairAt apart' (rectangleCap flats) cap bounded hf
  refine ⟨m,p,hits,sz,?_,g,e,range,one,zero,?_,?_,cost⟩
  · intro v one zero i
    rw [ev v one zero i,rectangleSource]
  · intro i
    simpa only [rectangleSource] using rowsOK i
  · intro i j lt
    have hm := (memFlatPairs i j).2 lt
    obtain ⟨d,hd,he⟩ := List.mem_iff_getElem.mp hm
    have eq : pairAt ⟨d,hd⟩ = (i,j) := he
    have h := proof ⟨d,hd⟩
    rw [eq] at h
    exact h

private theorem apartOnTwo (a b : Affine.System)
    (h : ∀ x y : Bool, Affine.holds a [x,y] = true → Affine.holds b [x,y] = false) :
    Affine.Apart 2 a b := by
  intro x sz hx
  cases x with
  | nil => cases sz
  | cons a tl =>
    cases tl with
    | nil => cases sz
    | cons b tl =>
      cases tl with
      | nil => exact h a b hx
      | cons _ _ => simp at sz

private def sampleA : Affine.System := [⟨[true],false⟩,⟨[false,true],false⟩]
private def sampleB : Affine.System := [⟨[true],false⟩,⟨[false,true],true⟩]
private def sampleC : Affine.System := [⟨[true],true⟩]
private def family : List Affine.System := [sampleA,sampleB,sampleC]

/-- All three exclusion clauses name the same three IDs; in particular
    the left flat has one hit ID even across two distinct witnesses. -/
example : ∃ m, ∃ hits : Wiring 3 m, ∃ g, ∃ _ : Emission [] g,
    [((hits 0).val,false),((hits 1).val,false)] ∈ g ∧
    [((hits 0).val,false),((hits 2).val,false)] ∈ g ∧
    [((hits 1).val,false),((hits 2).val,false)] ∈ g := by
  have ab : Affine.Apart 2 sampleA sampleB := apartOnTwo _ _
    (by intro a b; cases a <;> cases b <;> decide)
  have ac : Affine.Apart 2 sampleA sampleC := apartOnTwo _ _
    (by intro a b; cases a <;> cases b <;> decide)
  have bc : Affine.Apart 2 sampleB sampleC := apartOnTwo _ _
    (by intro a b; cases a <;> cases b <;> decide)
  have apart : family.Pairwise (Affine.Apart 2) := by
    simp [family,List.pairwise_cons,ab,ac,bc]
  obtain ⟨m,_,hits,_,_,g,e,_,_,_,_,proof,_⟩ := emitAllFlatExclusions (n := 2) (f := []) [0,1]
    family apart (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> decide) (by simp [Bounded])
  change Wiring 3 m at hits
  change ∀ i j : Fin 3, i.val < j.val → _ at proof
  exact ⟨m,hits,g,e,proof 0 1 (by decide),proof 0 2 (by decide),proof 1 2 (by decide)⟩

end HittingXor.ER
