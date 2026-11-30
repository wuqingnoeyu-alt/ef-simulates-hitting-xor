import HittingXor.StateClauses
import HittingXor.CircuitWiring
import HittingXor.AffineNormalization

namespace HittingXor.ER

/-- Three parity accumulators for the sum row, first row and second row.
    The fourth input is the shared coordinate. Masks are compiled into gates. -/
def parityColumn (a b : Bool) : Circuit 4 19 :=
  .gate (3,true) (3,a) (by decide) (by change 3 < _; decide) <|
  .gate (3,true) (3,b) (by decide) (by change 3 < _; decide) <|
  .gate (3,true) (3,xor a b) (by decide) (by change 3 < _; decide) <|
  .gate (0,true) (6,false) (by decide) (by decide) <|
  .gate (0,false) (6,true) (by decide) (by decide) <|
  .gate (7,false) (8,false) (by decide) (by decide) <|
  .gate (9,false) (9,false) (by decide) (by decide) <|
  .gate (1,true) (4,false) (by decide) (by decide) <|
  .gate (1,false) (4,true) (by decide) (by decide) <|
  .gate (11,false) (12,false) (by decide) (by decide) <|
  .gate (13,false) (13,false) (by decide) (by decide) <|
  .gate (2,true) (5,false) (by decide) (by decide) <|
  .gate (2,false) (5,true) (by decide) (by decide) <|
  .gate (15,false) (16,false) (by decide) (by decide) <|
  .gate (17,false) (17,false) (by decide) (by decide) .stop

def parityOut (i : Fin 3) : Fin 19 :=
  if i = 0 then 10 else if i = 1 then 14 else 18

private theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

def parityMask (a b : Bool) (i : Fin 3) : Bool :=
  if i = 0 then xor a b else if i = 1 then a else b

set_option maxHeartbeats 3500000 in
theorem parityColumnBits (a b : Bool) (v : Valuation) (i : Fin 3) :
    (parityColumn a b).evaluate v (parityOut i).val =
      xor (v i.val) (parityMask a b i && v 3) := by
  rcases fin3 i with rfl | rfl | rfl
  all_goals
    simp only [show (parityOut (0 : Fin 3)).val = 10 by rfl,
      show (parityOut (1 : Fin 3)).val = 14 by rfl,
      show (parityOut (2 : Fin 3)).val = 18 by rfl,
      show (0 : Fin 3).val = 0 by rfl, show (1 : Fin 3).val = 1 by rfl,
      show (2 : Fin 3).val = 2 by rfl]
    cases a <;> cases b <;>
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp [parityColumn,parityOut,parityMask,Circuit.evaluate,evaluateAnd,signedValue,h0,h1,h2,h3]

/-- State 0 is the XOR of states 1 and 2. -/
def xorState (row : Fin 3 → Bool) : Bool := row 0 == xor (row 1) (row 2)

def XorIn (f : Cnf) (w : Fin 3 → Nat) : Prop :=
  ∀ row, xorState row = false → forbidState w row ∈ f

def columnWires (old : Wiring 3 base) (input : Fin base) : Wiring 4 base :=
  fun i => if hi : i.val < 3 then old ⟨i.val,hi⟩ else input

def parityInstance (old : Wiring 3 base) (input : Fin base) (a b : Bool) : Instance 19 base :=
  (parityColumn a b).instantiate (columnWires old input)

def nextParity (q : Instance 19 base) : Wiring 3 q.finish :=
  fun i => q.outputWires (parityOut i)

theorem parityInstanceBits (old : Wiring 3 base) (input : Fin base) (a b : Bool)
    (v : Valuation) (i : Fin 3) :
    (parityInstance old input a b).circuit.evaluate v (nextParity (parityInstance old input a b) i).val =
      xor (v (old i).val) (parityMask a b i && v input.val) := by
  let w := columnWires old input
  let vals : Valuation := fun j => if h : j < 4 then v (w ⟨j,h⟩).val else false
  have agree : Agree w vals v := by intro j; simp [vals,j.isLt]
  change ((parityColumn a b).instantiate w).circuit.evaluate v
    (((parityColumn a b).instantiate w).outputWires (parityOut i)).val = _
  rw [← (parityColumn a b).instantiateEvaluate w agree (parityOut i), parityColumnBits]
  have h := i.isLt
  simp [vals,w,columnWires,h,show i.val < 4 by omega]

theorem parityColumnAdvance (old : Wiring 3 base) (input : Fin base) (a b : Bool)
    (prior : XorIn f (fun i => (old i).val)) :
    let q := parityInstance old input a b
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      XorIn g (fun i => (nextParity q i).val) ∧ t.cost ≤ 16128 := by
  dsimp only
  let q := parityInstance old input a b
  let xs := [(old 0).val,(old 1).val,(old 2).val,input.val]
  have hx (j : Nat) (hj : j ∈ xs) : j < base := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact (old 0).isLt
    · exact (old 1).isLt
    · exact (old 2).isLt
    · exact input.isLt
  have ho (i : Fin 3) : (old i).val ∈ xs := by
    rcases fin3 i with rfl | rfl | rfl <;> simp [xs]
  have transfer : KnownTransfer (columnWires old input) (fun _ => true) (fun j => xs.contains j) := by
    intro j _
    rcases fin4 j with rfl | rfl | rfl | rfl <;> simp [xs,columnWires,show ¬(3 : Fin 4).val < 3 by decide]
  have avail (i : Fin 3) : q.circuit.available (fun j => xs.contains j) (nextParity q i).val = true := by
    apply (parityColumn a b).instantiateAvailable _ transfer
    rcases fin3 i with rfl | rfl | rfl <;> cases a <;> cases b <;> decide
  have fresh (i : Fin 3) : base ≤ (nextParity q i).val := by
    apply (parityColumn a b).instantiateFreshOutput
    rcases fin3 i with rfl | rfl | rfl <;> decide
  have step (v : Valuation) (h : xorState (fun i => v (old i).val) = true) :
      xorState (fun i => q.circuit.evaluate v (nextParity q i).val) = true := by
    unfold xorState at h ⊢
    simp only [q,parityInstanceBits]
    have h' := h
    simp only [beq_iff_eq] at h'
    rw [h']
    cases a <;> cases b <;> cases v (old 1).val <;> cases v (old 2).val <;> cases v input.val <;> rfl
  obtain ⟨g,t,valid,sz⟩ := q.circuit.stateColumn xs hx
    (fun i => (old i).val) (fun i => (nextParity q i).val)
    (fun row => xorState row = true) xorState ho avail fresh step
    (fun row hr => prior row (by cases e : xorState row <;> simp_all))
  have finish := (parityColumn a b).instantiateSize (columnWires old input)
  have gap : q.finish - base = 15 := by change q.finish + 4 = base + 19 at finish; omega
  simp only [xs,List.length_cons,List.length_nil,gap] at sz
  exact ⟨g,t,valid,by omega⟩

/-- Seed the parity invariant from the RHS bit units; these can be positive
    or negative literals and may reuse the same constant wire. -/
theorem paritySeed (seed : Fin 3 → Nat) (rhs : Fin 3 → Bool)
    (consistent : xorState rhs = true) (units : ∀ i, [(seed i,rhs i)] ∈ f) :
    ∃ g, ∃ t : Trace f g, XorIn g seed ∧ t.cost ≤ 8 := by
  let cs := ((boolRows 3).filter (fun r => !xorState r)).map (forbidState seed)
  have emit (c : Clause) (hc : c ∈ cs) :
      ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 1 := by
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hc
    have bad : xorState row = false := by simpa using (List.mem_filter.mp hm).2
    have mismatch : ∃ i, rhs i ≠ row i := by
      apply Classical.byContradiction
      intro hn
      have same : rhs = row := by
        funext i
        exact Classical.byContradiction (fun h => hn ⟨i,h⟩)
      simp [same,bad] at consistent
    obtain ⟨i,hi⟩ := mismatch
    have he : rhs i = !row i := by
      cases h₁ : rhs i <;> cases h₂ : row i <;> simp_all
    have member : (seed i,rhs i) ∈ forbidState seed row := by
      rw [he]
      unfold forbidState
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val,by simp, by rw [List.getElem_ofFn]⟩
    have sub : ∀ l ∈ [(seed i,rhs i)], l ∈ forbidState seed row := by
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact member
    exact ⟨forbidState seed row :: f, .weak (units i) sub .nil, by simp, Nat.le_refl _⟩
  obtain ⟨g,t,haveAll,ht⟩ := deriveBatch f cs 1 emit
  refine ⟨g,t,?_,?_⟩
  · intro row bad
    exact haveAll _ (List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨boolRowsComplete row,by simp [bad]⟩,rfl⟩)
  · have hlen : cs.length ≤ 8 := by
      simpa [cs,boolRowsLength] using List.length_filter_le (fun r => !xorState r) (boolRows 3)
    omega

/-- Emit an actual unit for a zero-mask lane. A false local branch
    is discharged by the previous lane unit or by the column gates. -/
theorem parityColumnUnit (old : Wiring 3 base) (input : Fin base) (a b : Bool)
    (i : Fin 3) (s : Bool) (mask : parityMask a b i = false)
    (prior : [((old i).val,s)] ∈ f) :
    let q := parityInstance old input a b
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [((nextParity q i).val,s)] ∈ g ∧ t.cost ≤ 1920 := by
  dsimp only
  let q := parityInstance old input a b
  let xs := [(old 0).val,(old 1).val,(old 2).val,input.val]
  let kn := fun j => xs.contains j
  have bounded (j : Nat) (hj : j ∈ xs) : j < base := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact (old 0).isLt
    · exact (old 1).isLt
    · exact (old 2).isLt
    · exact input.isLt
  have oldMem : (old i).val ∈ xs := by
    rcases fin3 i with rfl | rfl | rfl <;> simp [xs]
  have transfer : KnownTransfer (columnWires old input) (fun _ => true) kn := by
    intro j _
    rcases fin4 j with rfl | rfl | rfl | rfl <;>
      simp [kn,xs,columnWires,show ¬(3 : Fin 4).val < 3 by decide]
  let wire := (nextParity q i).val
  have avail : q.circuit.available kn wire = true := by
    apply (parityColumn a b).instantiateAvailable _ transfer
    rcases fin3 i with rfl | rfl | rfl <;> cases a <;> cases b <;> decide
  have fresh : base ≤ wire := by
    apply (parityColumn a b).instantiateFreshOutput
    rcases fin3 i with rfl | rfl | rfl <;> decide
  have table (v : Valuation) : q.circuit.closesLocal f kn v [(wire,s)] 1 := by
    by_cases h : v (old i).val = s
    · have he : q.circuit.evaluate v wire = s := by
        change (parityInstance old input a b).circuit.evaluate v
          (nextParity (parityInstance old input a b) i).val = s
        rw [parityInstanceBits,mask,h]
        cases s <;> rfl
      exact Or.inl ⟨wire,fresh,avail,by simp [he]⟩
    · have hb : v (old i).val = !s := by
        generalize v (old i).val = x at h ⊢
        cases x <;> cases s <;> simp_all
      refine Or.inr ⟨[((old i).val,s)],prior,by simp,?_⟩
      intro l hm
      obtain rfl := List.mem_singleton.mp hm
      change q.circuit.available kn (old i).val = true ∧
        q.circuit.evaluate v (old i).val = !s
      rw [q.circuit.availableBelow _ (old i).isLt,q.circuit.evaluateBelow _ (old i).isLt]
      simp [kn,oldMem,hb]
  obtain ⟨g,t,h,sz⟩ := q.circuit.emitLocalFrom xs bounded table
  have e := (parityColumn a b).instantiateSize (columnWires old input)
  have gap : q.finish-base = 15 := by change q.finish+4 = base+19 at e; omega
  simp only [xs,List.length_cons,List.length_nil,gap] at sz
  exact ⟨g,t,h,by omega⟩

/-- Coordinate ID and membership of that coordinate in each of the two rows. -/
abbrev ParityCoordinate := Nat × Bool × Bool

def parityScan (v : Valuation) (i : Fin 3) (seed : Bool) :
    List ParityCoordinate → Bool
  | [] => seed
  | (j,a,b) :: rest => parityScan v i (xor seed (parityMask a b i && v j)) rest

private theorem parityScanCongr (v v' : Valuation) (i : Fin 3) (seed : Bool)
    (xs : List ParityCoordinate) (h : ∀ x ∈ xs, v x.1 = v' x.1) :
    parityScan v i seed xs = parityScan v' i seed xs := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨j,a,b⟩ := x
    have he := h (j,a,b) (List.mem_cons_self ..)
    simp only [parityScan]
    rw [he]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

set_option maxHeartbeats 900000 in
/-- Generate all the XOR relation clauses for two explicitly wired parity
    rows and their coefficient-wise sum, with linear gate and trace bounds.
    Only the relation for the initial constants is needed. -/
private theorem emitParityCore (xs : List ParityCoordinate)
    (inputBound : ∀ x ∈ xs, x.1 < base)
    (seed : Wiring 3 base) (initial : XorIn f (fun i => (seed i).val))
    (lane : Fin 3) (bit track : Bool)
    (seedUnit : track = true → [((seed lane).val,bit)] ∈ f)
    (zero : track = true → ∀ x ∈ xs, parityMask x.2.1 x.2.2 lane = false) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Wiring 3 finish,
      finish = base + 15*xs.length ∧
      (∀ v i, p.evaluate v (last i).val = parityScan v i (v (seed i).val) xs) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        XorIn g (fun i => (last i).val) ∧
        (track = true → [((last lane).val,bit)] ∈ g) ∧
        t.cost ≤ (16128+(if track then 1920 else 0))*xs.length := by
  induction xs generalizing base f with
  | nil => exact ⟨base,.stop,seed,by simp,by intros; rfl,f,.nil,initial,seedUnit,by simp [Trace.cost]⟩
  | cons x xs ih =>
    obtain ⟨id,a,b⟩ := x
    let input : Fin base := ⟨id, inputBound _ (List.mem_cons_self ..)⟩
    let q := parityInstance seed input a b
    have colSize : q.finish = base+15 := by
      have h := (parityColumn a b).instantiateSize (columnWires seed input)
      change q.finish+4 = base+19 at h
      omega
    obtain ⟨stem,t0,ht0,hc0⟩ := parityColumnAdvance seed input a b initial
    have extend : ∃ mid, ∃ tr : Trace (q.circuit.output f) mid,
        XorIn mid (fun i => (nextParity q i).val) ∧
        (track = true → [((nextParity q lane).val,bit)] ∈ mid) ∧
        tr.cost ≤ 16128+(if track then 1920 else 0) := by
      cases ht : track with
      | false => exact ⟨stem,t0,ht0,by simp,by simpa [ht] using hc0⟩
      | true =>
        obtain ⟨g,t,one,cost⟩ := parityColumnUnit seed input a b lane bit
          (zero ht _ (List.mem_cons_self ..)) (seedUnit ht)
        obtain ⟨h,tr,inc,hcost⟩ := t.rebase stem t0.keep
        refine ⟨h,t0.thenDo tr,fun row bad => tr.keep _ (ht0 row bad),fun _ => inc _ one,?_⟩
        rw [Trace.costThen,hcost]
        simp only [if_true]
        omega
    obtain ⟨mid,t,ht,hu,hcost⟩ := extend
    have hb (x : ParityCoordinate) (hx : x ∈ xs) : x.1 < base :=
      inputBound x (List.mem_cons_of_mem _ hx)
    have hz (on : track = true) (x : ParityCoordinate) (hx : x ∈ xs) :=
      zero on x (List.mem_cons_of_mem _ hx)
    obtain ⟨finish,p,last,sz,eval,out,u,inv,outUnit,ucost⟩ :=
      ih (fun x hx => by have := hb x hx; omega) (nextParity q) ht hu hz
    let gates := p.output (q.circuit.output f)
    obtain ⟨g1,t1,inc1,cost1⟩ := t.rebase gates (p.keep _)
    have future : ∀ c ∈ p.output mid, c ∈ g1 :=
      p.outputSub (q.circuit.output f) mid g1 t1.keep inc1
    obtain ⟨g2,t2,inc2,cost2⟩ := u.rebase g1 future
    let seq := q.circuit.thenDo p
    have heq : seq.output f = gates := q.circuit.outputThen p f
    refine ⟨finish,seq,last,?_,?_,g2,heq.symm ▸ t1.thenDo t2,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro v i
      rw [show seq.evaluate v = p.evaluate (q.circuit.evaluate v) from q.circuit.evaluateThen p v,eval]
      rw [show q.circuit.evaluate v (nextParity q i).val =
          xor (v (seed i).val) (parityMask a b i && v id) from parityInstanceBits seed input a b v i]
      simp only [parityScan]
      exact parityScanCongr _ _ _ _ xs (fun x hx => q.circuit.evaluateBelow v (hb x hx))
    · intro row hrow
      exact inc2 _ (inv row hrow)
    · intro on
      exact inc2 _ (outUnit on)
    · have concat : (t1.thenDo t2).cost = t.cost + u.cost := by
        rw [Trace.costThen,cost1,cost2]
      have sameCost :
          (heq.symm ▸ t1.thenDo t2 : Trace (seq.output f) g2).cost = (t1.thenDo t2).cost := by
        generalize t1.thenDo t2 = trace
        generalize seq.output f = other at heq ⊢
        subst other
        rfl
      rw [sameCost,concat]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      cases track <;> simp_all <;> omega

/-- Emit the relation without spending trace steps tracking a constant. -/
theorem emitParityRelation (xs : List ParityCoordinate)
    (inputBound : ∀ x ∈ xs, x.1 < base)
    (seed : Wiring 3 base) (initial : XorIn f (fun i => (seed i).val)) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Wiring 3 finish,
      finish = base + 15*xs.length ∧
      (∀ v i, p.evaluate v (last i).val = parityScan v i (v (seed i).val) xs) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        XorIn g (fun i => (last i).val) ∧ t.cost ≤ 16128*xs.length := by
  obtain ⟨finish,p,last,sz,ev,g,t,h,_,cost⟩ :=
    emitParityCore xs inputBound seed initial 0 false false (by simp) (by simp)
  exact ⟨finish,p,last,sz,ev,g,t,h,by simpa using cost⟩

/-- If one parity lane has no active coefficients, emit its constant
    unit on the SAME output wire as the generated XOR relation. -/
theorem emitParityConstant (xs : List ParityCoordinate)
    (inputBound : ∀ x ∈ xs, x.1 < base)
    (seed : Wiring 3 base) (initial : XorIn f (fun i => (seed i).val))
    (lane : Fin 3) (bit : Bool) (unit : [((seed lane).val,bit)] ∈ f)
    (zero : ∀ x ∈ xs, parityMask x.2.1 x.2.2 lane = false) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Wiring 3 finish,
      finish = base + 15*xs.length ∧
      (∀ v i, p.evaluate v (last i).val = parityScan v i (v (seed i).val) xs) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        XorIn g (fun i => (last i).val) ∧
        [((last lane).val,bit)] ∈ g ∧ t.cost ≤ 18048*xs.length := by
  obtain ⟨finish,p,last,sz,ev,g,t,inv,out,cost⟩ :=
    emitParityCore xs inputBound seed initial lane bit true (fun _ => unit) (fun _ => zero)
  exact ⟨finish,p,last,sz,ev,g,t,inv,out rfl,by simpa using cost⟩

/-- Extract the exact zero-input clause consumed by the guarded witness compiler. -/
theorem parityZeroClause (w : Fin 3 → Nat) (h : XorIn f w) :
    [(w 0,false),(w 1,true),(w 2,true)] ∈ f := by
  let bad : Fin 3 → Bool := fun i => i == 0
  have b : xorState bad = false := by decide
  exact h bad b

/-- A canonical coordinate list from coefficient rows, padding omitted
    coefficients with zero and ignoring entries beyond the input dimension. -/
def parityCoordinates : List Nat → List Bool → List Bool → List ParityCoordinate
  | [], _, _ => []
  | j :: js, a, b =>
    (j,a.headD false,b.headD false) :: parityCoordinates js (a.drop 1) (b.drop 1)

def parityCoeffs (a b : List Bool) (i : Fin 3) : List Bool :=
  if i = 0 then Affine.addBits a b else if i = 1 then a else b

theorem parityCoordinatesLength (ws : List Nat) (a b : List Bool) :
    (parityCoordinates ws a b).length = ws.length := by
  induction ws generalizing a b with
  | nil => rfl
  | cons j js ih => simp [parityCoordinates,ih]

theorem parityCoordinateBound (ws : List Nat) (a b : List Bool)
    (h : ∀ j ∈ ws, j < base) : ∀ x ∈ parityCoordinates ws a b, x.1 < base := by
  induction ws generalizing a b with
  | nil => simp [parityCoordinates]
  | cons j js ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h _ (List.mem_cons_self ..)
    · exact ih _ _ (fun k hk => h k (List.mem_cons_of_mem _ hk)) _ hx

/-- The wiring computes the actual affine parity, not just a related
    sequence of arbitrary gate outputs. -/
theorem parityScanCoeffs (v : Valuation) (i : Fin 3) (s : Bool)
    (ws : List Nat) (a b : List Bool) :
    parityScan v i s (parityCoordinates ws a b) =
      Affine.bx s (Affine.dot (parityCoeffs a b i) (ws.map v)) := by
  have dotNil (l : List Bool) : Affine.dot l [] = false := by cases l <;> rfl
  have dotCons (l : List Bool) (x : Bool) (xs : List Bool) :
      Affine.dot l (x :: xs) =
        xor (l.headD false && x) (Affine.dot (l.drop 1) xs) := by
    cases l with
    | nil => simp [Affine.dot]
    | cons t ts =>
      change Affine.bx (t && x) (Affine.dot ts xs) = xor (t && x) (Affine.dot ts xs)
      cases (t && x) <;> cases Affine.dot ts xs <;> rfl
  have head (a b : List Bool) :
      (parityCoeffs a b i).headD false = parityMask (a.headD false) (b.headD false) i := by
    rcases fin3 i with rfl | rfl | rfl
    · cases a with
      | nil => cases b with
        | nil => rfl
        | cons b bs => cases b <;> rfl
      | cons a as =>
        cases b with
        | nil => cases a <;> rfl
        | cons b bs => cases a <;> cases b <;> rfl
    · rfl
    · rfl
  have tail (a b : List Bool) :
      (parityCoeffs a b i).drop 1 = parityCoeffs (a.drop 1) (b.drop 1) i := by
    rcases fin3 i with rfl | rfl | rfl
    · have az (l : List Bool) : Affine.addBits l [] = l := by cases l <;> rfl
      cases a <;> cases b <;> simp [parityCoeffs,Affine.addBits,az]
    · rfl
    · rfl
  induction ws generalizing a b s with
  | nil => simp [parityCoordinates,parityScan,dotNil,Affine.bx]
  | cons j js ih =>
    simp only [parityCoordinates,parityScan,ih,List.map_cons,dotCons,head,tail]
    generalize (parityMask (a.headD false) (b.headD false) i && v j) = u
    generalize Affine.dot (parityCoeffs (a.drop 1) (b.drop 1) i) (List.map v js) = t
    cases s <;> cases u <;> cases t <;> rfl

/-- The public two-row generator: start with the three known RHS bits and
    return a concrete zero-row clause about the actual equation wires. -/
theorem emitAffinePair (ws : List Nat) (a b : Affine.Equation)
    (bounded : ∀ j ∈ ws, j < base) (seed : Wiring 3 base)
    (units : ∀ i, [((seed i).val,parityMask a.rhs b.rhs i)] ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Wiring 3 finish,
      finish = base + 15*ws.length ∧
      (∀ v, (∀ i, v (seed i).val = parityMask a.rhs b.rhs i) →
        ∀ i, p.evaluate v (last i).val =
          Affine.deficit (if i = 0 then Affine.addEquations a b else if i = 1 then a else b)
            (ws.map v)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        [((last 0).val,false),((last 1).val,true),((last 2).val,true)] ∈ g ∧
        t.cost ≤ 16128*ws.length+8 := by
  have consist : xorState (parityMask a.rhs b.rhs) = true := by
    cases a.rhs <;> cases b.rhs <;> rfl
  obtain ⟨mid,init,inv,initCost⟩ := paritySeed _ _ consist units
  let coords := parityCoordinates ws a.bits b.bits
  obtain ⟨finish,p,last,size,semantics,g,t,hx,hcost⟩ :=
    emitParityRelation coords (parityCoordinateBound ws a.bits b.bits bounded) seed inv
  obtain ⟨g1,t1,inc1,cost1⟩ := init.rebase (p.output f) (p.keep _)
  obtain ⟨g2,t2,inc2,cost2⟩ := t.rebase g1 (p.outputSub f mid g1 t1.keep inc1)
  have hlen : coords.length = ws.length := parityCoordinatesLength ws a.bits b.bits
  refine ⟨finish,p,last,by simpa [hlen] using size,?_,g2,t1.thenDo t2,
    inc2 _ (parityZeroClause _ hx),?_⟩
  · intro v rhs i
    rw [semantics,parityScanCoeffs,rhs i]
    have paritySymm (x y : Bool) : Affine.bx x y = Affine.bx y x := by
      cases x <;> cases y <;> rfl
    rw [paritySymm]
    rcases fin3 i with rfl | rfl | rfl
    · simp [parityCoeffs,parityMask,Affine.addEquations,Affine.deficit]
      generalize a.rhs = k
      generalize b.rhs = l
      cases k <;> cases l <;> rfl
    · rfl
    · rfl
  · change t.cost ≤ 16128 * coords.length at hcost
    rw [hlen] at hcost
    rw [Trace.costThen,cost1,cost2]
    omega

/-- Coefficient-zero hypotheses from a normalized witness give a zero
    sum lane. Trailing coefficients outside the active width are ignored. -/
theorem zeroSumCoordinates (ws : List Nat) (a b : List Bool)
    (zero : ∀ z ∈ (Affine.addBits a b).take ws.length, z = false) :
    ∀ x ∈ parityCoordinates ws a b, parityMask x.2.1 x.2.2 0 = false := by
  have head (l r : List Bool) :
      (Affine.addBits l r).headD false = xor (l.headD false) (r.headD false) := by
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    | cons a as =>
      cases r with
      | nil => cases a <;> rfl
      | cons b bs => cases a <;> cases b <;> rfl
  have az (l : List Bool) : Affine.addBits l [] = l := by cases l <;> rfl
  have tail (l r : List Bool) :
      (Affine.addBits l r).drop 1 = Affine.addBits (l.drop 1) (r.drop 1) := by
    cases l <;> cases r <;> simp [Affine.addBits,az]
  induction ws generalizing a b with
  | nil => simp [parityCoordinates]
  | cons j js ih =>
    have facts : (Affine.addBits a b).headD false = false ∧
        ∀ z ∈ ((Affine.addBits a b).drop 1).take js.length, z = false := by
      cases h : Affine.addBits a b with
      | nil => simp
      | cons c cs =>
        have hhead := zero c (by simp [h])
        have htail (z : Bool) (hz : z ∈ cs.take js.length) := zero z (by simp [h,hz])
        exact ⟨hhead,htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · change xor (a.headD false) (b.headD false) = false
      exact (head a b).symm.trans facts.1
    · have tz := facts.2
      rw [tail] at tz
      exact ih _ _ tz x hx

/-- Contradictory normalized affine pair: derive both the XOR zero-row
    clause and the constant-one unit using the SAME sum wire. -/
theorem emitContradictoryAffinePair (ws : List Nat) (a b : Affine.Equation)
    (bounded : ∀ j ∈ ws, j < base) (seed : Wiring 3 base)
    (units : ∀ i, [((seed i).val,parityMask a.rhs b.rhs i)] ∈ f)
    (one : (Affine.addEquations a b).rhs = true)
    (zero : ∀ z ∈ (Affine.addEquations a b).bits.take ws.length, z = false) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Wiring 3 finish,
      finish = base + 15*ws.length ∧
      (∀ v i, p.evaluate v (last i).val =
        parityScan v i (v (seed i).val) (parityCoordinates ws a.bits b.bits)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        [((last 0).val,false),((last 1).val,true),((last 2).val,true)] ∈ g ∧
        [((last 0).val,true)] ∈ g ∧ t.cost ≤ 18048*ws.length+8 := by
  have consist : xorState (parityMask a.rhs b.rhs) = true := by
    cases a.rhs <;> cases b.rhs <;> rfl
  have he : parityMask a.rhs b.rhs 0 = true := by
    change xor a.rhs b.rhs = true
    change Affine.bx a.rhs b.rhs = true at one
    generalize a.rhs = x at one ⊢
    generalize b.rhs = y at one ⊢
    cases x <;> cases y <;> exact one
  have hu : [((seed 0).val,true)] ∈ f := he ▸ units 0
  obtain ⟨stem,prep,inv,pc⟩ := paritySeed _ _ consist units
  let xs := parityCoordinates ws a.bits b.bits
  obtain ⟨finish,p,last,sz,sem,g,t,rel,final,cost⟩ :=
    emitParityConstant xs (parityCoordinateBound ws a.bits b.bits bounded) seed inv
      0 true (prep.keep _ hu) (zeroSumCoordinates ws a.bits b.bits zero)
  have len : xs.length = ws.length := parityCoordinatesLength ws a.bits b.bits
  obtain ⟨g1,t1,inc,c1⟩ := prep.rebase (p.output f) (p.keep _)
  obtain ⟨g2,t2,inc2,c2⟩ := t.rebase g1 (p.outputSub f stem g1 t1.keep inc)
  refine ⟨finish,p,last,by simpa [len] using sz,sem,g2,t1.thenDo t2,
    inc2 _ (parityZeroClause _ rel),inc2 _ final,?_⟩
  change t.cost ≤ 18048*xs.length at cost
  rw [len] at cost
  rw [Trace.costThen,c1,c2]
  omega


end HittingXor.ER
