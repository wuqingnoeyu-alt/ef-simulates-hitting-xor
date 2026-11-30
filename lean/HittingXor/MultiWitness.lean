import HittingXor.FlatConflict
import HittingXor.AtomTracks

namespace HittingXor.ER

/-- The first r slots are canonical original rows. Each job owns only
    its r+1 prefix states, never a second copy of an original row. -/
def sharedTerm (q : Nat) (i : Fin r) : Fin (r+q*(r+1)) := Fin.castAdd (q*(r+1)) i

private def jobBlock (j : Fin q) (i : Fin (r+1)) : Fin (q*(r+1)) :=
  ⟨(r+1)*j.val+i.val,by
    have h := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt j.isLt)
    change (r+1)*(j.val+1) ≤ (r+1)*q at h
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (r+1) q] at h
    have := i.isLt
    omega⟩

def sharedPrefix (j : Fin q) (i : Fin (r+1)) : Fin (r+q*(r+1)) :=
  Fin.natAdd r (jobBlock j i)

def sharedLane (j : Fin q) (i : Fin (2*r+1)) : Fin (r+q*(r+1)) :=
  if h : i.val ≤ r then sharedPrefix j ⟨i.val,by omega⟩
  else sharedTerm q ⟨i.val-(r+1),by have := i.isLt; omega⟩

@[simp] theorem sharedLaneTerm (j : Fin q) (i : Fin r) :
    sharedLane j (termLane i) = sharedTerm q i := by
  have h : ¬ r+1+i.val ≤ r := by omega
  simp [sharedLane,termLane,h]
  congr 1
  apply Fin.ext
  change r+1+i.val-(r+1) = i.val
  omega

@[simp] theorem sharedLanePrefix (j : Fin q) (i : Nat) (h : i ≤ r) :
    sharedLane j (prefixLane r i h) = sharedPrefix j ⟨i,by omega⟩ := by
  simp [sharedLane,prefixLane,h]

def multiBits (choose : Fin q → Fin r → Bool) (row : Fin r → Bool) :
    Fin (r+q*(r+1)) → Bool :=
  Fin.addCases row (fun p =>
    let j : Fin q := ⟨p.val/(r+1),
      (Nat.div_lt_iff_lt_mul (by omega)).2 p.isLt⟩
    prefixParity (fun i => choose j i && row i) (p.val%(r+1)))

@[simp] theorem multiBitsTerm (choose : Fin q → Fin r → Bool) (row : Fin r → Bool) (i : Fin r) :
    multiBits choose row (sharedTerm q i) = row i := by
  simp [multiBits,sharedTerm,Fin.addCases_left]

@[simp] theorem multiBitsPrefix (choose : Fin q → Fin r → Bool) (row : Fin r → Bool)
    (j : Fin q) (i : Fin (r+1)) :
    multiBits choose row (sharedPrefix j i) = prefixParity (fun k => choose j k && row k) i.val := by
  simp only [multiBits,sharedPrefix,Fin.addCases_right,jobBlock]
  change prefixParity (fun k => choose ⟨((r+1)*j.val+i.val)/(r+1),_⟩ k && row k)
    (((r+1)*j.val+i.val)%(r+1)) = _
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  have eq : (⟨((r+1)*j.val+i.val)/(r+1),by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    exact (jobBlock j i).isLt⟩ : Fin q) = j := by
    apply Fin.ext
    change ((r+1)*j.val+i.val)/(r+1) = j.val
    rw [Nat.mul_add_div (m := r+1) (by omega),Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  exact congrArg (fun l => prefixParity (fun k => choose l k && row k) i.val) eq

@[simp] theorem multiBitsLocal (choose : Fin q → Fin r → Bool) (row : Fin r → Bool)
    (j : Fin q) (i : Fin (2*r+1)) :
    multiBits choose row (sharedLane j i) = chainBits (choose j) row i := by
  unfold sharedLane chainBits
  split
  · rename_i yes
    simp [yes]
  · rename_i no
    simp [no]

def embedRule (j : Fin q) (rule : ParityRule (2*r+1)) : ParityRule (r+q*(r+1)) :=
  { arity := rule.arity, small := rule.small,
    index := fun i => sharedLane j (rule.index i), valid := rule.valid }

private theorem fromEmbed (j : Fin q) (rule : ParityRule (2*r+1))
    (w : Wiring (r+q*(r+1)) n) (h : (embedRule j rule).Holds f w) :
    rule.Holds f (fun i => w (sharedLane j i)) := h

def networkRules (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool) :
    List (ParityRule (r+q*(r+1))) :=
  (List.ofFn fun j : Fin q => j).flatMap fun j =>
    (contradictionRules (choose j) (terminal j)).map (embedRule j)

private theorem networkCases (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool)
    (rule : ParityRule (r+q*(r+1))) :
    rule ∈ networkRules choose terminal ↔
      ∃ j : Fin q, ∃ localRule ∈ contradictionRules (choose j) (terminal j),
        embedRule j localRule = rule := by
  constructor
  · intro hr
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨localRule,hl,e⟩ := List.mem_map.mp hj
    exact ⟨j,localRule,hl,e⟩
  · rintro ⟨j,localRule,hl,rfl⟩
    have hm : j ∈ List.ofFn (fun j : Fin q => j) :=
      List.mem_iff_getElem.mpr ⟨j.val,by simp,by rw [List.getElem_ofFn]⟩
    exact List.mem_flatMap.mpr ⟨j,hm,List.mem_map.mpr ⟨localRule,hl,rfl⟩⟩

private theorem lengthConstantSum (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem networkRulesLength (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool) :
    (networkRules choose terminal).length = q*(r+2) := by
  unfold networkRules
  rw [List.length_flatMap]
  have cf : (List.length ∘ fun j : Fin q =>
       List.map (embedRule j) (contradictionRules (choose j) (terminal j))) =
      fun _ => r+2 := by
    funext j
    simp [Function.comp_apply,contradictionRules]
  rw [cf,lengthConstantSum,List.length_ofFn]

private theorem localCases (choose : Fin r → Bool) (b : Bool) (rule : ParityRule (2*r+1))
    (hr : rule ∈ contradictionRules choose b) :
    rule = fixedRule (prefixLane r 0 (Nat.zero_le _)) false ∨
    rule = fixedRule (prefixLane r r (Nat.le_refl _)) b ∨
    ∃ i : Fin r, rule = stepRule choose i := by
  rcases List.mem_cons.mp hr with first | rest
  · exact Or.inl first
  rcases List.mem_cons.mp rest with second | rest
  · exact Or.inr (Or.inl second)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp rest
  rw [List.getElem_ofFn] at eq
  exact Or.inr (Or.inr ⟨_,eq.symm⟩)

def multiCoords (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) : List (SharedCoordinate (r+q*(r+1))) :=
  List.ofFn fun j : Fin ws.length =>
    (ws[j.val],multiBits choose (fun i => (rows i).bits[j.val]?.getD false))

/-- The addressed coordinates of one actual equation, in scan order. -/
def rowCoordinates (ws : List Nat) (e : Affine.Equation) : List (Nat × Bool) :=
  List.ofFn fun j : Fin ws.length => (ws[j.val],e.bits[j.val]?.getD false)

def rowSeed (truth zeroId : Nat) (e : Affine.Equation) : Nat :=
  if e.rhs then truth else zeroId

theorem multiCoordsForRow (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (i : Fin r) :
    ((multiCoords ws rows choose).map fun x => (x.1,x.2 (sharedTerm q i))) =
      rowCoordinates ws (rows i) := by
  apply List.ext_getElem (by simp [multiCoords,rowCoordinates])
  intro j h₁ h₂
  simp [multiCoords,rowCoordinates,List.getElem_ofFn]

theorem rowCoordinatesCons (ws : List Nat) (input : Nat) (e : Affine.Equation) (choice : Bool) :
    rowCoordinates (input::ws) e = (input,Affine.head e) :: rowCoordinates ws (Affine.restrict e choice) := by
  unfold rowCoordinates
  rw [List.ofFn_succ]
  obtain ⟨bits,rhs⟩ := e
  cases bits with
  | nil => simp [Affine.head,Affine.restrict,Affine.tail]
  | cons b bits => simp [Affine.head,Affine.restrict,Affine.tail]

theorem rowSeedUnit {f : Cnf} (truth zeroId : Nat) (e : Affine.Equation)
    (one : [(truth,true)] ∈ f) (zeroUnit : [(zeroId,false)] ∈ f) :
    [(rowSeed truth zeroId e,e.rhs)] ∈ f := by
  cases h : e.rhs <;> simp [rowSeed,h,one,zeroUnit]

private theorem memberMultiCoords (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (x : SharedCoordinate (r+q*(r+1)))
    (h : x ∈ multiCoords ws rows choose) :
    ∃ i : Fin ws.length, x =
      (ws[i.val], multiBits choose (fun k => (rows k).bits[i.val]?.getD false)) := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  unfold multiCoords at hi e
  rw [List.getElem_ofFn] at e
  exact ⟨_,e.symm⟩

/-- Syntactic outputs for one witness, on a view of the one global set of
    wires. The term lanes in different jobs are definitionally shared. -/
def MultiFacts (f : Cnf) (w : Wiring (r+q*(r+1)) n)
    (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool) (j : Fin q) : Prop :=
  [((w (sharedLane j (prefixLane r 0 (Nat.zero_le _)))).val,false)] ∈ f ∧
  [((w (sharedLane j (prefixLane r r (Nat.le_refl _)))).val,terminal j)] ∈ f ∧
  ∀ i : Fin r,
    [((w (sharedLane j (prefixLane r (i.val+1) i.isLt))).val,false),
     ((w (sharedLane j (prefixLane r i.val (Nat.le_of_lt i.isLt)))).val,true),
     ((w (sharedLane j (pickedTerm (choose j) i))).val,true)] ∈ f

/-- Compile all requested chains in the same actual circuit. The input
    to each finite cut is a single coordinate and at most three old
    lane values, independent of how many other jobs are allocated. -/
theorem emitMultiParityTracked (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool)
    (bounded : ∀ j ∈ ws, j < n) (seed : Wiring (r+q*(r+1)) n)
    (units : ∀ i, [((seed i).val,multiBits choose (fun k => (rows k).rhs) i)] ∈ f)
    (rhs : ∀ j, prefixParity (fun i => choose j i && (rows i).rhs) r = terminal j)
    (zero : ∀ x : Fin ws.length, ∀ j : Fin q,
      prefixParity (fun i => choose j i && (rows i).bits[x.val]?.getD false) r = false)
    (tracks : List (AtomTrack (r+q*(r+1))))
    (small : ∀ a ∈ tracks, a.input < n)
    (start : ∀ a ∈ tracks, multiBits choose (fun k => (rows k).rhs) a.lane = a.rhs)
    (supp : ∀ j : Fin ws.length, ∀ a ∈ tracks,
      multiBits choose (fun i => (rows i).bits[j.val]?.getD false) a.lane = true → ws[j.val] = a.input) :
    let k := r+q*(r+1)
    let jobs := q*(r+2)
    ∃ m, ∃ p : Circuit n m, ∃ last : Wiring k m,
      m = n+ws.length*(5*k) ∧
      (∀ v i, p.evaluate v (last i).val = sharedScan v i (v (seed i).val) (multiCoords ws rows choose)) ∧
      (∀ i : Fin r, ParityLaneScan (p.output []) n m (seed (sharedTerm q i)).val
        (rowCoordinates ws (rows i)) (last (sharedTerm q i)).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ j, MultiFacts g last choose terminal j) ∧
        (∀ a ∈ tracks, a.Holds g last (a.scan false (multiCoords ws rows choose))) ∧
        t.cost ≤ 8*jobs+2*tracks.length+
          ws.length*(jobs*(128*(35*k+21))+tracks.length*(8*(35*k+18))) := by
  dsimp only
  let rules := networkRules choose terminal
  have init (rule : ParityRule (r+q*(r+1))) (hr : rule ∈ rules) :
      rule.valid (fun i => multiBits choose (fun k => (rows k).rhs) (rule.index i)) = true := by
    obtain ⟨j,l,hl,rfl⟩ := (networkCases choose terminal rule).1 hr
    change l.valid (fun i => multiBits choose (fun k => (rows k).rhs) (sharedLane j (l.index i))) = true
    simp only [multiBitsLocal]
    rcases localCases (choose j) (terminal j) l hl with rfl | rfl | ⟨i,rfl⟩
    · apply fixedSeed; simp [prefixParity]
    · apply fixedSeed; simpa using rhs j
    · exact stepSeed (choose j) _ i
  obtain ⟨mid,s,prior,sc⟩ := seedSharedParity seed _ rules units init
  obtain ⟨initial,y,atoms,yc⟩ := seedAtomTracks (f := mid) seed tracks
    (fun a ha => s.keep _ (start a ha ▸ units a.lane))
  let xs := multiCoords ws rows choose
  have bdd (x : SharedCoordinate (r+q*(r+1))) (hx : x ∈ xs) : x.1 < n := by
    obtain ⟨j,rfl⟩ := memberMultiCoords ws rows choose x hx
    exact bounded _ (List.getElem_mem j.isLt)
  have invariant (x : SharedCoordinate (r+q*(r+1))) (hx : x ∈ xs)
      (rule : ParityRule (r+q*(r+1))) (hr : rule ∈ rules) : rule.Preserved x.2 := by
    obtain ⟨k,rfl⟩ := memberMultiCoords ws rows choose x hx
    obtain ⟨j,l,hl,rfl⟩ := (networkCases choose terminal rule).1 hr
    intro row h
    change l.valid row = true at h
    change l.valid (fun i => xor (row i)
      (multiBits choose (fun i => (rows i).bits[k.val]?.getD false) (sharedLane j (l.index i)))) = true
    simp only [multiBitsLocal]
    have preserve : l.Preserved (chainBits (choose j) (fun i => (rows i).bits[k.val]?.getD false)) := by
      rcases localCases (choose j) (terminal j) l hl with rfl | rfl | ⟨i,rfl⟩
      · apply fixedPreserve; simp [prefixParity]
      · apply fixedPreserve; simpa using zero k j
      · exact stepPreserve (choose j) _ i
    exact preserve row h
  have support (x : SharedCoordinate (r+q*(r+1))) (hx : x ∈ xs) (a : AtomTrack (r+q*(r+1)))
      (ha : a ∈ tracks) (mask : x.2 a.lane = true) : x.1 = a.input := by
    obtain ⟨j,rfl⟩ := memberMultiCoords ws rows choose x hx
    exact supp j a ha mask
  obtain ⟨m,p,last,sz,sem,frames,g,t,h,tracked,tc⟩ := emitTrackedParity xs bdd seed rules
    (fun rule hr row bad => y.keep _ (prior rule hr row bad)) invariant
    tracks (fun _ => false) small support atoms
  obtain ⟨stem,u,inc,uc⟩ := (s.thenDo y).rebase (p.output f) (p.keep _)
  obtain ⟨out,v,final,vc⟩ := t.rebase stem (p.outputSub _ _ _ u.keep inc)
  have jobs : rules.length = q*(r+2) := networkRulesLength choose terminal
  have width : xs.length = ws.length := by simp [xs,multiCoords]
  have fact (j : Fin q) (l : ParityRule (2*r+1))
      (mem : l ∈ contradictionRules (choose j) (terminal j)) :
      l.Holds out (fun i => last (sharedLane j i)) := by
    apply fromEmbed j
    intro row bad
    exact final _ (h _ ((networkCases choose terminal _).2 ⟨j,l,mem,rfl⟩) row bad)
  refine ⟨m,p,last,by simpa [width] using sz,sem,?_,out,u.thenDo v,?_,(fun a ha b => final _ (tracked a ha b)),?_⟩
  · intro i
    have path := frames (sharedTerm q i)
    rw [show (xs.map fun x => (x.1,x.2 (sharedTerm q i))) = rowCoordinates ws (rows i) from
      multiCoordsForRow ws rows choose i] at path
    exact path
  · intro j

    let z := prefixLane r 0 (Nat.zero_le _)
    let endL := prefixLane r r (Nat.le_refl _)
    refine ⟨fixedUnit z false _ (fact j (fixedRule z false) (by simp [contradictionRules,z])),
      fixedUnit endL (terminal j) _ (fact j (fixedRule endL (terminal j)) (by simp [contradictionRules,endL])),?_⟩
    intro i
    have mem : stepRule (choose j) i ∈ List.ofFn (fun k : Fin r => stepRule (choose j) k) :=
      List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩
    exact parityZeroClause _ (fact j (stepRule (choose j) i) (by simp [contradictionRules,mem]))
  · rw [Trace.costThen,uc,vc,Trace.costThen]
    rw [jobs] at sc
    rw [jobs,width] at tc
    omega

theorem emitMultiParity (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (terminal : Fin q → Bool)
    (bounded : ∀ j ∈ ws, j < n) (seed : Wiring (r+q*(r+1)) n)
    (units : ∀ i, [((seed i).val,multiBits choose (fun k => (rows k).rhs) i)] ∈ f)
    (rhs : ∀ j, prefixParity (fun i => choose j i && (rows i).rhs) r = terminal j)
    (zero : ∀ x : Fin ws.length, ∀ j : Fin q,
      prefixParity (fun i => choose j i && (rows i).bits[x.val]?.getD false) r = false) :
    let k := r+q*(r+1)
    let jobs := q*(r+2)
    ∃ m, ∃ p : Circuit n m, ∃ last : Wiring k m,
      m = n+ws.length*(5*k) ∧
      (∀ v i, p.evaluate v (last i).val = sharedScan v i (v (seed i).val) (multiCoords ws rows choose)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ j, MultiFacts g last choose terminal j) ∧
        t.cost ≤ 8*jobs+ws.length*(jobs*(128*(35*k+21))) := by
  obtain ⟨m,p,last,sz,sem,_,g,t,facts,_,cost⟩ :=
    emitMultiParityTracked ws rows choose terminal bounded seed units rhs zero []
      (by simp) (by simp) (by simp)
  exact ⟨m,p,last,sz,sem,g,t,facts,by simpa using cost⟩

private theorem scanAgreement (v : Valuation) (i : Fin a) (j : Fin b) (s : Bool)
    (xs : List (SharedCoordinate a)) (ys : List (SharedCoordinate b))
    (h : xs.map (fun x => (x.1,x.2 i)) = ys.map (fun y => (y.1,y.2 j))) :
    sharedScan v i s xs = sharedScan v j s ys := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all [sharedScan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨xx,xm⟩ := x
      obtain ⟨yy,ym⟩ := y
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      simp only [sharedScan,h.1.1,h.1.2]
      exact ih _ _ h.2

/-- Reading a global row produces the exact original affine parity even
    when there are no pair jobs (the empty and singleton families). -/
theorem multiTermScan (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin q → Fin r → Bool) (i : Fin r) (v : Valuation) (s : Bool) :
    sharedScan v (sharedTerm q i) s (multiCoords ws rows choose) =
      xor s (Affine.dot (rows i).bits (ws.map v)) := by
  rw [← witnessTermScan rows (fun _ => true) i v ws s]
  apply scanAgreement
  unfold multiCoords witnessCoords
  apply List.ext_getElem (by simp)
  intro j hl hr
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn,List.getElem_ofFn]
  simp

end HittingXor.ER
