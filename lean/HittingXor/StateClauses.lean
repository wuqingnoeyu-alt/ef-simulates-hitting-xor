import HittingXor.CircuitCut

namespace HittingXor.ER

/-- Exclude a single state valuation without a new membership gate.
    A fixed number of state bits gives a fixed upper bound on these clauses. -/
def forbidState (wires : Fin n -> Nat) (row : Fin n -> Bool) : Clause :=
  List.ofFn (fun i => (wires i, !row i))

private theorem forbidWidth (wires : Fin n -> Nat) (row : Fin n -> Bool) :
    (forbidState wires row).length = n := by simp [forbidState]

private theorem inForbid {wires : Fin n -> Nat} {row : Fin n -> Bool} (i : Fin n) :
    (wires i, !row i) ∈ forbidState wires row := by
  unfold forbidState
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by rw [List.getElem_ofFn]⟩

private theorem forbidWitness {wires : Fin n -> Nat} {row : Fin n -> Bool}
    (h : l ∈ forbidState wires row) : ∃ i, (wires i, !row i) = l := by
  unfold forbidState at h
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_ofFn] at eq
  exact ⟨⟨j, by simpa using hj⟩,eq⟩

private theorem notBitOfNe {a b : Bool} (h : a ≠ b) : a = (!b) := by
  cases a <;> cases b <;> simp_all

/-- Emit an actual next-state exclusion using only the current column gates
    and the already-derived exclusions of old states. The partitioning
    budget counts just the state and input bits read in this column. -/
theorem Circuit.stateTransition (p : Circuit n k) (xs : List Nat)
    (input : forall j, j ∈ xs -> j < n)
    (old : Fin a -> Nat) (new : Fin b -> Nat)
    (current : (Fin a -> Bool) -> Prop) (next : (Fin b -> Bool) -> Prop)
    (oldInputs : forall i, old i ∈ xs)
    (newAvailable : forall i, p.available (fun j => xs.contains j) (new i) = true)
    (newGate : forall i, n ≤ new i)
    (step : forall v : Valuation, current (fun i => v (old i)) ->
      next (fun i => p.evaluate v (new i)))
    (premises : forall row, ¬ current row -> forbidState old row ∈ f)
    (bad : Fin b -> Bool) (hbad : ¬ next bad) :
    ∃ g, ∃ t : Trace (p.output f) g, forbidState new bad ∈ g ∧
      t.cost + 2 ≤ (7*(k-n)+3*a+12) * 2^xs.length := by
  apply p.emitLocalFrom xs input
  intro v
  by_cases earlier : current (fun i => v (old i))
  · have differs : ∃ i, p.evaluate v (new i) ≠ bad i := by
      apply Classical.byContradiction
      intro hn
      have eq : (fun i => p.evaluate v (new i)) = bad := by
        funext i
        exact Classical.byContradiction (fun hi => hn ⟨i,hi⟩)
      exact hbad (eq ▸ step v earlier)
    obtain ⟨i,hi⟩ := differs
    refine Or.inl ⟨new i,newGate i,newAvailable i,?_⟩
    rw [notBitOfNe hi]
    exact inForbid i
  · refine Or.inr ⟨forbidState old (fun i => v (old i)),premises _ earlier,by simp [forbidWidth],?_⟩
    intro l hl
    obtain ⟨i,rfl⟩ := forbidWitness hl
    have ht := input _ (oldInputs i)
    change p.available (fun j => xs.contains j) (old i) = true ∧
      p.evaluate v (old i) = !!(v (old i))
    rw [p.availableBelow _ ht, p.evaluateBelow _ ht]
    simp [oldInputs]

/-- Replay a derived batch in an enlarged context. Earlier instructions
    are referenced, not replayed, and the number of new steps is unchanged. -/
theorem Trace.rebase (t : Trace f g) (base : Cnf) (inc : forall c, c ∈ f -> c ∈ base) :
    ∃ h, ∃ u : Trace base h, (forall c, c ∈ g -> c ∈ h) ∧ u.cost = t.cost := by
  induction t generalizing base with
  | nil => exact ⟨base,.nil,inc,rfl⟩
  | @weak f g a b hm sub rest ih =>
    have keep (c : Clause) (hc : c ∈ b::f) : c ∈ b::base := by
      rcases List.mem_cons.mp hc with rfl | old
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (inc _ old)
    obtain ⟨h,u,hh,sz⟩ := ih (b::base) keep
    exact ⟨h,.weak (inc a hm) sub u,hh,by simp [Trace.cost,sz]⟩
  | @res f g v a b s left right rest ih =>
    let r := resolvent s a b
    have keep (c : Clause) (hc : c ∈ r::f) : c ∈ r::base := by
      rcases List.mem_cons.mp hc with rfl | old
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (inc _ old)
    obtain ⟨h,u,hh,sz⟩ := ih (r::base) keep
    exact ⟨h,.res (inc _ left) (inc _ right) u,hh,by simp [Trace.cost,sz]⟩

/-- Assemble a finite batch of conclusions, keeping every original clause
    available between rows. A cost charge is made once per actual row. -/
theorem deriveBatch (f : Cnf) (cs : List Clause) (budget : Nat)
    (steps : forall c, c ∈ cs -> ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ budget) :
    ∃ g, ∃ t : Trace f g, (forall c, c ∈ cs -> c ∈ g) ∧ t.cost ≤ cs.length * budget := by
  induction cs with
  | nil => exact ⟨f,.nil,by simp,by simp [Trace.cost]⟩
  | cons c cs ih =>
    obtain ⟨g,t,all,sz⟩ := ih (fun d h => steps d (List.mem_cons_of_mem _ h))
    obtain ⟨h,u,hc,hu⟩ := steps c (List.mem_cons_self ..)
    obtain ⟨k,v,inc,hv⟩ := u.rebase g t.keep
    refine ⟨k,t.thenDo v,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · exact inc _ hc
      · exact v.keep _ (all _ hm)
    · rw [Trace.costThen,hv,List.length_cons,Nat.add_mul]
      omega


/-- Only states of the fixed local machine are enumerated; never full words. -/
def boolRows : (r : Nat) -> List (Fin r -> Bool)
  | 0 => [Fin.elim0]
  | r+1 =>
    (boolRows r).map (fun f i => Fin.cases false f i) ++ (boolRows r).map (fun f i => Fin.cases true f i)

theorem boolRowsLength (r : Nat) : (boolRows r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [boolRows,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

theorem boolRowsComplete (row : Fin r -> Bool) : row ∈ boolRows r := by
  induction r with
  | zero =>
    have h : row = Fin.elim0 := funext (fun i => i.elim0)
    simp [boolRows,h]
  | succ r ih =>
    let low : Fin r -> Bool := fun i => row i.succ
    have eq : Fin.cases (row 0) low = row := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [low]
    have lowMem := ih low
    simp only [boolRows, List.mem_append, List.mem_map]
    cases h : row 0 with
    | false =>
      exact Or.inl ⟨low,lowMem,h ▸ eq⟩
    | true =>
      exact Or.inr ⟨low,lowMem,h ▸ eq⟩

/-- Derive the entire next invariant; including gate step accounting
    separately, the cost per column is constant for a fixed template. -/
theorem Circuit.stateColumn (p : Circuit n k) (xs : List Nat)
    (input : forall j, j ∈ xs -> j < n)
    (old : Fin a -> Nat) (new : Fin b -> Nat)
    (current : (Fin a -> Bool) -> Prop) (next : (Fin b -> Bool) -> Bool)
    (oldInputs : forall i, old i ∈ xs)
    (newAvailable : forall i, p.available (fun j => xs.contains j) (new i) = true)
    (newGate : forall i, n ≤ new i)
    (step : forall v : Valuation, current (fun i => v (old i)) ->
      next (fun i => p.evaluate v (new i)) = true)
    (premises : forall row, ¬ current row -> forbidState old row ∈ f) :
    ∃ g, ∃ t : Trace (p.output f) g,
      (forall row, next row = false -> forbidState new row ∈ g) ∧
      t.cost ≤ 2^b * ((7*(k-n)+3*a+12) * 2^xs.length) := by
  let rows := (boolRows b).filter (fun r => !next r)
  let clauses := rows.map (forbidState new)
  let budget := (7*(k-n)+3*a+12) * 2^xs.length
  have proof (c : Clause) (hm : c ∈ clauses) :
      ∃ g, ∃ t : Trace (p.output f) g, c ∈ g ∧ t.cost ≤ budget := by
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hm
    have hn := (List.mem_filter.mp hr).2
    have hb : next row = false := by
      cases h : next row <;> simp_all
    obtain ⟨g,t,ht,sz⟩ := p.stateTransition xs input old new current
      (fun row => next row = true) oldInputs newAvailable newGate step premises row (by simp [hb])
    exact ⟨g,t,ht,by change t.cost+2 ≤ budget at sz; omega⟩
  obtain ⟨g,t,all,sz⟩ := deriveBatch (p.output f) clauses budget proof
  refine ⟨g,t,?_,?_⟩
  · intro row hr
    exact all _ (List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨boolRowsComplete row,by simp [hr]⟩,rfl⟩)
  · have hrows : clauses.length ≤ 2^b := by
      simp only [clauses,List.length_map]
      rw [← boolRowsLength b]
      exact List.length_filter_le _ _
    exact Nat.le_trans sz (Nat.mul_le_mul_right _ hrows)


set_option maxHeartbeats 1000000 in
/-- Initialize a fixed-width invariant from its seed units. Distinct input
    positions may share a wire when they have the same seed bit. -/
theorem seedStateFromUnits (ok : (Fin n -> Bool) -> Bool) (seed : Fin n -> Bool)
    (init : ok seed = true) (prior : Fin n -> Nat)
    (units : ∀ i, [(prior i,seed i)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      (∀ row, ok row = false -> forbidState prior row ∈ g) ∧ t.cost ≤ 2^n := by
  let rows := (boolRows n).filter fun r => !ok r
  let cs := rows.map (forbidState prior)
  obtain ⟨g,t,all,sz⟩ := deriveBatch f cs 1 (by
    intro c hc
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hc
    have hb := (List.mem_filter.mp hm).2
    have ne : ∃ i, row i ≠ seed i := by
      apply Classical.byContradiction
      intro hn
      have e : row = seed := by
        funext i
        apply Classical.byContradiction
        intro hi
        exact hn ⟨i,hi⟩
      simp [e,init] at hb
    obtain ⟨i,hi⟩ := ne
    have b : (!row i) = seed i := by
      cases h : row i <;> cases k : seed i <;> simp_all
    have hmem : (prior i, !row i) ∈ forbidState prior row := by
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val,by simpa only [forbidState,List.length_ofFn] using i.isLt,
        by simp only [forbidState,List.getElem_ofFn]⟩
    have sub : ∀ l ∈ ([(prior i,seed i)] : Clause), l ∈ forbidState prior row := by
      intro l hl
      have e : l = (prior i,seed i) := by simpa using hl
      rw [e,← b]
      exact hmem
    exact ⟨_, .weak (units i) sub .nil, List.mem_cons_self ..,Nat.le_refl 1⟩)
  refine ⟨g,t,?_,?_⟩
  · intro row h
    apply all
    exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨boolRowsComplete row,by simp [h]⟩,rfl⟩
  · have hr := List.length_filter_le (fun r => !ok r) (boolRows n)
    rw [boolRowsLength] at hr
    have hlen : cs.length = rows.length := by simp only [cs,List.length_map]
    rw [hlen,Nat.mul_one] at sz
    exact Nat.le_trans sz hr

/-- Project a clause from the final invariant using only its eight state
    wires. Target indices denote actual outputs of the arithmetic circuit. -/
theorem projectStateClause (ok : (Fin n -> Bool) -> Bool) (wires : Fin n -> Nat) (injective : ∀ i j, wires i = wires j -> i = j)
    (earlier : ∀ row, ok row = false -> forbidState wires row ∈ f)
    (target : List (Fin n × Bool)) (row : Fin n -> Bool)
    (pins : ∀ l ∈ target, row l.1 = !l.2)
    (denied : ∀ s : Fin n -> Bool, (∀ l ∈ target, s l.1 = !l.2) -> ok s = false) :
    let c := target.map fun l => (wires l.1,l.2)
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost + 2 ≤ (3*n+3)*2^n := by
  classical
  dsimp only
  let xs := List.ofFn wires
  let seed : Valuation := fun j =>
    if h : ∃ i, wires i = j then row (Classical.choose h) else false
  have hs (i : Fin n) : seed (wires i) = row i := by
    have h : ∃ j, wires j = wires i := ⟨i,rfl⟩
    have e := injective (Classical.choose h) i (Classical.choose_spec h)
    simp [seed,h,e]
  have mp := emitPinnedClause (f := f) (c := target.map fun l => (wires l.1,l.2)) (w := n)
    xs seed (by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      exact (hs p.1).trans (pins p hp))
    (by
      intro v hv
      let s : Fin n -> Bool := fun i => v (wires i)
      have e : ok s = false := denied s (fun l hl => hv _ (List.mem_map.mpr ⟨l,hl,rfl⟩))
      refine ⟨forbidState wires s,earlier s e,by simp [forbidState],?_⟩
      intro l hl
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hl
      have h : j < n := by simpa only [forbidState,List.length_ofFn] using hj
      have eql : (wires ⟨j,h⟩,!s ⟨j,h⟩) = l := by simpa only [forbidState,List.getElem_ofFn] using eq
      rw [← eql]
      constructor
      · apply List.mem_append.mpr
        left
        apply List.mem_iff_getElem.mpr
        exact ⟨j,by simpa only [xs,List.length_ofFn] using h,by simp only [xs,List.getElem_ofFn]⟩
      · simp [s])
  obtain ⟨g,t,hm,sz⟩ := mp
  have len : xs.length = n := by simp only [xs,List.length_ofFn]
  rw [len] at sz
  exact ⟨g,t,hm,sz⟩

end HittingXor.ER
