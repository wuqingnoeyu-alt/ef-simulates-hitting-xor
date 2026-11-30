import HittingXor.SharedParity

namespace HittingXor.ER

/-- Separate term lanes and prefix lanes, with the same prefix wire used
    on both sides of successive additions. -/
def prefixLane (r : Nat) (i : Nat) (h : i ≤ r) : Fin (2*r+1) := ⟨i,by omega⟩
def termLane (i : Fin r) : Fin (2*r+1) := ⟨r+1+i.val,by have := i.isLt; omega⟩

def prefixParity (row : Fin r → Bool) : Nat → Bool
  | 0 => false
  | i+1 => xor (prefixParity row i) (if h : i < r then row ⟨i,h⟩ else false)

def chainBits (choose row : Fin r → Bool) : Fin (2*r+1) → Bool :=
  fun i => if h : i.val ≤ r then prefixParity (fun j => choose j && row j) i.val
    else row ⟨i.val-(r+1),by have := i.isLt; omega⟩

@[simp] theorem chainBitsPrefix (choose row : Fin r → Bool) (i : Nat) (h : i ≤ r) :
    chainBits choose row (prefixLane r i h) = prefixParity (fun j => choose j && row j) i := by
  simp [chainBits,prefixLane,h]

@[simp] theorem chainBitsTerm (choose row : Fin r → Bool) (i : Fin r) :
    chainBits choose row (termLane i) = row i := by
  have h : ¬ r+1+i.val ≤ r := by omega
  simp [chainBits,termLane,h]
  congr 1
  apply Fin.ext
  change r+1+i.val-(r+1) = i.val
  omega

def pickedTerm (choose : Fin r → Bool) (i : Fin r) : Fin (2*r+1) :=
  if choose i then termLane i else prefixLane r 0 (Nat.zero_le r)

@[simp] theorem chainBitsPicked (choose row : Fin r → Bool) (i : Fin r) :
    chainBits choose row (pickedTerm choose i) = (choose i && row i) := by
  cases h : choose i <;> simp [pickedTerm,h,prefixParity]

def stepRule (choose : Fin r → Bool) (i : Fin r) : ParityRule (2*r+1) where
  arity := 3
  small := by decide
  index := fun j => if j = 0 then prefixLane r (i.val+1) i.isLt
    else if j = 1 then prefixLane r i.val (Nat.le_of_lt i.isLt) else pickedTerm choose i
  valid := xorState

def fixedRule (i : Fin r) (b : Bool) : ParityRule r where
  arity := 1
  small := by decide
  index := fun _ => i
  valid := fun row => row 0 == b

theorem stepSeed (choose row : Fin r → Bool) (i : Fin r) :
    (stepRule choose i).valid (fun j => chainBits choose row ((stepRule choose i).index j)) = true := by
  simp [stepRule,xorState,prefixParity,i.isLt]

theorem stepPreserve (choose row : Fin r → Bool) (i : Fin r) :
    (stepRule choose i).Preserved (chainBits choose row) := by
  intro v h
  change (Fin 3 → Bool) at v
  have h' : v 0 = xor (v 1) (v 2) := by simpa [stepRule,xorState] using h
  change xorState (fun j => xor (v j) (chainBits choose row ((stepRule choose i).index j))) = true
  simp [stepRule,xorState,prefixParity,i.isLt,h']
  generalize v 1 = x
  generalize v 2 = y
  generalize prefixParity (fun j => choose j && row j) i.val = a
  generalize (choose i && row i) = b
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem fixedSeed (i : Fin r) (b : Bool) (bits : Fin r → Bool) (same : bits i = b) :
    (fixedRule i b).valid (fun j => bits ((fixedRule i b).index j)) = true := by
  simp [fixedRule,same]

theorem fixedPreserve (i : Fin r) (b : Bool) (bits : Fin r → Bool) (zero : bits i = false) :
    (fixedRule i b).Preserved bits := by
  intro v h
  change (Fin 1 → Bool) at v
  change (v 0 == b) = true at h
  simpa [fixedRule,zero] using h

theorem fixedUnit (i : Fin r) (b : Bool) (w : Wiring r n) (h : (fixedRule i b).Holds f w) :
    [((w i).val,b)] ∈ f := by
  have key := h (fun _ => !b) (by cases b <;> rfl)
  cases b <;> exact key

private theorem stepClause (choose : Fin r → Bool) (i : Fin r) (w : Wiring (2*r+1) n) (h : (stepRule choose i).Holds f w) :
    [((w (prefixLane r (i.val+1) i.isLt)).val,false),
     ((w (prefixLane r i.val (Nat.le_of_lt i.isLt))).val,true),((w (pickedTerm choose i)).val,true)] ∈ f :=
  parityZeroClause _ h

def contradictionRules (choose : Fin r → Bool) (terminal : Bool) : List (ParityRule (2*r+1)) :=
  fixedRule (prefixLane r 0 (Nat.zero_le r)) false ::
    fixedRule (prefixLane r r (Nat.le_refl _)) terminal :: List.ofFn (fun i : Fin r => stepRule choose i)

/-- Coordinates use the actual equation coefficients. Short rows are
    padded with zero and bits beyond the active width do not participate. -/
def witnessCoords (ws : List Nat) (rows : Fin r → Affine.Equation) (choose : Fin r → Bool) :
    List (SharedCoordinate (2*r+1)) :=
  List.ofFn fun j : Fin ws.length =>
    (ws[j.val],chainBits choose (fun i => (rows i).bits[j.val]?.getD false))

private theorem memberCoords (ws : List Nat) (rows : Fin r → Affine.Equation) (choose : Fin r → Bool)
    (x : SharedCoordinate (2*r+1)) (hx : x ∈ witnessCoords ws rows choose) :
    ∃ j : Fin ws.length, x = (ws[j.val],chainBits choose (fun i => (rows i).bits[j.val]?.getD false)) := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  unfold witnessCoords at hj he
  rw [List.getElem_ofFn] at he
  exact ⟨_,he.symm⟩

/-- Emit all additions of a normalized contradiction in one shared
    network. No chain links or parity relations are premises. -/
theorem emitSelectedParity (ws : List Nat) (rows : Fin r → Affine.Equation)
    (choose : Fin r → Bool) (terminal : Bool)
    (bounded : ∀ j ∈ ws, j < n) (seed : Wiring (2*r+1) n)
    (units : ∀ i, [((seed i).val,chainBits choose (fun j => (rows j).rhs) i)] ∈ f)
    (one : prefixParity (fun j => choose j && (rows j).rhs) r = terminal)
    (zero : ∀ j : Fin ws.length, prefixParity (fun i => choose i && (rows i).bits[j.val]?.getD false) r = false) :
    ∃ m, ∃ p : Circuit n m, ∃ last : Wiring (2*r+1) m,
      m = n+ws.length*(5*(2*r+1)) ∧
      (∀ v i, p.evaluate v (last i).val =
        sharedScan v i (v (seed i).val) (witnessCoords ws rows choose)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        [((last (prefixLane r 0 (Nat.zero_le _))).val,false)] ∈ g ∧
        [((last (prefixLane r r (Nat.le_refl _))).val,terminal)] ∈ g ∧
        (∀ i : Fin r,
          [((last (prefixLane r (i.val+1) i.isLt)).val,false),
           ((last (prefixLane r i.val (Nat.le_of_lt i.isLt))).val,true),
           ((last (pickedTerm choose i)).val,true)] ∈ g) ∧
        t.cost ≤ 8*(r+2)+ws.length*((r+2)*(128*(35*(2*r+1)+21))) := by
  let rules := contradictionRules choose terminal
  have ruleCases (q : ParityRule (2*r+1)) (hq : q ∈ rules) :
      q = fixedRule (prefixLane r 0 (Nat.zero_le _)) false ∨
      q = fixedRule (prefixLane r r (Nat.le_refl _)) terminal ∨ ∃ i : Fin r, q = stepRule choose i := by
    rcases List.mem_cons.mp hq with first | rest
    · exact Or.inl first
    rcases List.mem_cons.mp rest with first | rest
    · exact Or.inr (Or.inl first)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp rest
    rw [List.getElem_ofFn] at he
    exact Or.inr (Or.inr ⟨_,he.symm⟩)
  obtain ⟨stem,t,prior,tc⟩ := seedSharedParity seed _ rules units (by
    intro q hq
    rcases ruleCases q hq with rfl | rfl | ⟨i,rfl⟩
    · apply fixedSeed
      simp [prefixParity]
    · apply fixedSeed
      simpa using one
    · exact stepSeed choose _ i)
  let xs := witnessCoords ws rows choose
  have hb (x : SharedCoordinate (2*r+1)) (hx : x ∈ xs) : x.1 < n := by
    obtain ⟨j,rfl⟩ := memberCoords ws rows choose x hx
    exact bounded _ (List.getElem_mem j.isLt)
  have hp (x : SharedCoordinate (2*r+1)) (hx : x ∈ xs) (q : ParityRule (2*r+1)) (hq : q ∈ rules) :
      q.Preserved x.2 := by
    obtain ⟨j,rfl⟩ := memberCoords ws rows choose x hx
    rcases ruleCases q hq with rfl | rfl | ⟨i,rfl⟩
    · apply fixedPreserve
      simp [prefixParity]
    · apply fixedPreserve
      simpa using zero j
    · exact stepPreserve choose (fun k => (rows k).bits[j.val]?.getD false) i
  obtain ⟨m,p,last,sz,ev,_,g,u,h,uc⟩ := emitSharedParity xs hb seed rules prior hp
  obtain ⟨a,v,inc,vc⟩ := t.rebase (p.output f) (p.keep _)
  obtain ⟨out,z,lastIn,zc⟩ := u.rebase a (p.outputSub _ _ _ v.keep inc)
  have nr : rules.length = r+2 := by simp [rules,contradictionRules]
  have nc : xs.length = ws.length := by simp [xs,witnessCoords]
  refine ⟨m,p,last,by simpa [nc] using sz,ev,out,v.thenDo z,?_,?_,?_,?_⟩
  · exact lastIn _ (fixedUnit _ _ _ (h _ (by simp [rules,contradictionRules])))
  · exact lastIn _ (fixedUnit _ _ _ (h _ (by simp [rules,contradictionRules])))
  · intro i
    have hm : stepRule choose i ∈ List.ofFn (fun j : Fin r => stepRule choose j) := by
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩
    exact lastIn _ (stepClause choose i last (h _ (by simp [rules,contradictionRules,hm])))
  · rw [Trace.costThen,vc,zc]
    rw [nr] at tc
    rw [nr,nc] at uc
    omega

private theorem witnessCoordsCons (x : Nat) (xs : List Nat) (rows : Fin r → Affine.Equation) (choose : Fin r → Bool) :
    witnessCoords (x::xs) rows choose =
      (x,chainBits choose (fun i => (rows i).bits[0]?.getD false)) ::
        witnessCoords xs (fun i => ⟨(rows i).bits.tail,(rows i).rhs⟩) choose := by
  unfold witnessCoords
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  apply Prod.ext
  · rfl
  · change chainBits choose (fun i => (rows i).bits[j.val+1]?.getD false) =
      chainBits choose (fun i => (rows i).bits.tail[j.val]?.getD false)
    apply congrArg (chainBits choose)
    funext i
    rw [List.getElem?_tail]

/-- Term outputs are the original affine deficits, including RHS and
    the padding convention, not merely free inputs to the chain. -/
theorem witnessTermScan (rows : Fin r → Affine.Equation) (choose : Fin r → Bool) (i : Fin r)
    (v : Valuation) (ws : List Nat) (s : Bool) :
    sharedScan v (termLane i) s (witnessCoords ws rows choose) =
      xor s (Affine.dot (rows i).bits (ws.map v)) := by
  induction ws generalizing rows s with
  | nil => cases hb : (rows i).bits <;> simp [witnessCoords,sharedScan,Affine.dot,hb]
  | cons j js ih =>
    rw [witnessCoordsCons,sharedScan,chainBitsTerm,ih]
    cases h : (rows i).bits with
    | nil =>
      simp [h,Affine.dot]
    | cons b bs =>
      simp only [List.map_cons,h,List.tail_cons,Affine.dot,List.getElem?_cons_zero,
        Option.getD_some]
      generalize Affine.dot bs (List.map v js) = z
      generalize v j = x
      cases s <;> cases b <;> cases z <;> cases x <;> rfl

end HittingXor.ER
