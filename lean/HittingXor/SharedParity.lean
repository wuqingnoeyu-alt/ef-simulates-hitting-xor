import HittingXor.AffineChain
import HittingXor.TwinGates

namespace HittingXor.ER

def parityLane (b : Bool) : Circuit 2 7 :=
  .gate (1,true) (1,b) (by decide) (by change 1 < 2; decide) <|
  .gate (0,true) (2,false) (by decide) (by decide) <|
  .gate (0,false) (2,true) (by decide) (by decide) <|
  .gate (3,false) (4,false) (by decide) (by decide) <|
  .gate (5,false) (5,false) (by decide) (by decide) .stop

theorem parityLaneBits (b : Bool) (v : Valuation) :
    (parityLane b).evaluate v 6 = xor (v 0) (b && v 1) := by
  cases b <;> cases h : v 0 <;> cases k : v 1 <;>
    simp [parityLane,Circuit.evaluate,evaluateAnd,signedValue,h,k]

/-- Retain the original five gate IDs and their arena. No copied witness
    circuit is needed for a later branch-restriction proof. -/
structure ParityLaneFrame (f : Cnf) (lo hi seed input : Nat) (mask : Bool)
    (last : Nat) : Prop where
  realize : ∃ ids : Nat → Nat,
    (parityLane mask).Realized f ids ∧ ids 0 = seed ∧ ids 1 = input ∧
      ids 6 = last ∧ ∀ j, 2 ≤ j → j < 7 → lo ≤ ids j ∧ ids j < hi

theorem ParityLaneFrame.transport (a : ParityLaneFrame f lo hi seed input mask last)
    (keep : ∀ c ∈ f, c ∈ g) (low : lo' ≤ lo) (high : hi ≤ hi') :
    ParityLaneFrame g lo' hi' seed input mask last := by
  obtain ⟨ids,r,x,y,z,range⟩ := a.realize
  exact ⟨⟨ids,r.mono keep,x,y,z,fun j l h =>
    ⟨Nat.le_trans low (range j l h).1,Nat.lt_of_lt_of_le (range j l h).2 high⟩⟩⟩

/-- The ordered chronological frames retain the state wire passed
    between successive coordinates of the same lane. -/
inductive ParityLaneScan (f : Cnf) (lo hi : Nat) : Nat → List (Nat × Bool) → Nat → Prop
  | nil : ParityLaneScan f lo hi seed [] seed
  | cons : ParityLaneFrame f lo hi seed j b mid → ParityLaneScan f lo hi mid xs last →
      ParityLaneScan f lo hi seed ((j,b)::xs) last

theorem ParityLaneScan.transport (a : ParityLaneScan f lo hi seed xs last)
    (keep : ∀ c ∈ f, c ∈ g) (low : lo' ≤ lo) (high : hi ≤ hi') :
    ParityLaneScan g lo' hi' seed xs last := by
  induction a with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.transport keep low high) ih

private def laneWiring (u j : Fin n) : Wiring 2 n := fun i => if i = 0 then u else j

private theorem allocLane (u j : Fin n) (b : Bool) :
    ∃ m, ∃ p : Circuit n m, ∃ z : Fin m,
      m = n+5 ∧ n ≤ z.val ∧
      (∀ v, p.evaluate v z.val = xor (v u.val) (b && v j.val)) ∧
      (∀ k, k u.val = true → k j.val = true → p.available k z.val = true) ∧
      ParityLaneFrame (p.output []) n m u.val j.val b z.val := by
  let w := laneWiring u j
  let q := (parityLane b).instantiate w
  let z := (q.outputWires (6 : Fin 7))
  have sz := (parityLane b).instantiateSize w
  change q.finish+2 = n+7 at sz
  refine ⟨q.finish,q.circuit,z,by omega,
    (parityLane b).instantiateFreshOutput w _ (by decide),?_,?_,?_⟩
  · intro v
    let vals : Valuation := fun i => if i = 0 then v u.val else v j.val
    have agree : Agree w vals v := by
      intro i
      by_cases h : i = 0
      · subst i; rfl
      · have hn : i.val ≠ 0 := fun e => h (Fin.ext e)
        simp [w,laneWiring,vals,h,hn]
    change ((parityLane b).instantiate w).circuit.evaluate v
      (((parityLane b).instantiate w).outputWires (6 : Fin 7)).val = _
    rw [← (parityLane b).instantiateEvaluate w agree (6 : Fin 7)]
    change (parityLane b).evaluate vals 6 = _
    rw [parityLaneBits]
    rfl
  · intro k ku kj
    have transfer : KnownTransfer w (fun _ => true) k := by
      intro i _
      by_cases h : i = 0 <;> simp [w,laneWiring,h,ku,kj]
    apply (parityLane b).instantiateAvailable w transfer
    cases b <;> decide

  · have h0 : q.ids 0 = u.val := (parityLane b).instantiateOldOutput w 0 (by decide)
    have h1 : q.ids 1 = j.val := (parityLane b).instantiateOldOutput w 1 (by decide)
    have h6 : q.ids 6 = z.val := rfl
    refine ⟨⟨q.ids,(parityLane b).instantiateRealized w [],h0,h1,h6,?_⟩⟩
    intro i lo hi
    have eq : q.ids i = (q.outputWires ⟨i,hi⟩).val := by simp [Instance.ids,hi]
    rw [eq]
    exact ⟨(parityLane b).instantiateFreshOutput w ⟨i,hi⟩ lo,(q.outputWires ⟨i,hi⟩).isLt⟩

private def liftWire (nle : n ≤ m) (x : Fin n) : Fin m :=
  ⟨x.val,Nat.lt_of_lt_of_le x.isLt nle⟩

/-- Allocate exactly one next-state wire per lane. All relations that
    mention a lane will use that very same output ID. -/
theorem sharedParityColumn (old : Wiring r n) (j : Fin n) (mask : Fin r → Bool) :
    ∃ m, ∃ p : Circuit n m, ∃ new : Wiring r m,
      m = n+5*r ∧ (∀ i, n ≤ (new i).val) ∧
      (∀ v i, p.evaluate v (new i).val = xor (v (old i).val) (mask i && v j.val)) ∧
      (∀ k i, k (old i).val = true → k j.val = true → p.available k (new i).val = true) ∧
      (∀ i, ParityLaneFrame (p.output []) n m (old i).val j.val (mask i) (new i).val) := by
  induction r generalizing n with
  | zero =>
    refine ⟨n,.stop,Fin.elim0,by omega,?_,?_,?_,?_⟩
    · intro i; exact i.elim0
    · intro v i; exact i.elim0
    · intro k i; exact i.elim0
    · intro i; exact i.elim0
  | succ r ih =>
    obtain ⟨mid,p,z,sz,fr,ev,av,framed⟩ := allocLane (old 0) j (mask 0)
    have le : n ≤ mid := by omega
    obtain ⟨m,q,zs,sz',fr',ev',av',framed'⟩ :=
      ih (fun i => liftWire le (old i.succ)) (liftWire le j) (fun i => mask i.succ)
    have le' : mid ≤ m := by omega
    let new : Wiring (r+1) m := Fin.cases (liftWire le' z) zs
    refine ⟨m,p.thenDo q,new,by omega,?_,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun x => ?_) i
      · simpa [new,liftWire] using fr
      · have hx := fr' x
        simp only [new,Fin.cases_succ]
        omega
    · intro v i
      rw [p.evaluateThen]
      refine Fin.cases ?_ (fun x => ?_) i
      · simp only [new,Fin.cases_zero]
        change q.evaluate (p.evaluate v) z.val = _
        rw [q.evaluateBelow _ z.isLt,ev]
      · simp only [new,Fin.cases_succ,ev']
        change xor (p.evaluate v (old x.succ).val)
          (mask x.succ && p.evaluate v j.val) = _
        rw [p.evaluateBelow _ (old x.succ).isLt,p.evaluateBelow _ j.isLt]
    · intro k i
      rw [Circuit.availableThen]
      refine Fin.cases ?_ (fun x => ?_) i
      · simp only [new,Fin.cases_zero]
        change _ → _ → q.available (p.available k) z.val = true
        rw [q.availableBelow _ z.isLt]
        exact av k
      · simp only [new,Fin.cases_succ]
        intro h hj
        apply av'
        · change p.available k (old x.succ).val = true
          rwa [p.availableBelow _ (old x.succ).isLt]
        · change p.available k j.val = true
          rwa [p.availableBelow _ j.isLt]

    · intro i
      rw [p.outputThen]
      refine Fin.cases ?_ (fun x => ?_) i
      · simpa [new,liftWire] using framed.transport (q.keep _) (Nat.le_refl _) le'
      · simpa [new,liftWire] using (framed' x).transport
          (q.outputMonotone (fun _ h => by simp at h)) le (Nat.le_refl _)

/-- A rule mentions at most three lanes. Different rules may share any of
    their lane indices; no pair-specific copies are allocated. -/
structure ParityRule (r : Nat) where
  arity : Nat
  small : arity ≤ 3
  index : Fin arity → Fin r
  valid : (Fin arity → Bool) → Bool

def ParityRule.Holds (rule : ParityRule r) (f : Cnf) (w : Wiring r n) : Prop :=
  ∀ row, rule.valid row = false →
    forbidState (fun i => (w (rule.index i)).val) row ∈ f

def ParityRule.Preserved (rule : ParityRule r) (mask : Fin r → Bool) : Prop :=
  ∀ row, rule.valid row = true →
    rule.valid (fun i => xor (row i) (mask (rule.index i))) = true

theorem emitSharedRules (old : Wiring r n) (j : Fin n) (mask : Fin r → Bool)
    (rules : List (ParityRule r))
    (prior : ∀ q ∈ rules, q.Holds f old)
    (preserve : ∀ q ∈ rules, q.Preserved mask)
    (p : Circuit n m) (new : Wiring r m) (sz : m = n+5*r)
    (fresh : ∀ i, n ≤ (new i).val)
    (ev : ∀ v i, p.evaluate v (new i).val = xor (v (old i).val) (mask i && v j.val))
    (avail : ∀ k i, k (old i).val = true → k j.val = true → p.available k (new i).val = true) :
    ∃ g, ∃ t : Trace (p.output f) g,
      (∀ q ∈ rules, q.Holds g new) ∧ t.cost ≤ rules.length * (128*(35*r+21)) := by
  let budget := 128*(35*r+21)
  have step (q : ParityRule r) (hq : q ∈ rules) :
      ∃ g, ∃ t : Trace (p.output f) g, q.Holds g new ∧ t.cost ≤ budget := by
    let ws := List.ofFn (fun i => (old (q.index i)).val) ++ [j.val]
    have hlen : ws.length = q.arity+1 := by simp [ws]
    have oldIn (i : Fin q.arity) : (old (q.index i)).val ∈ ws := by
      apply List.mem_append.mpr; left
      apply List.mem_iff_getElem.mpr
      exact ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩
    have jIn : j.val ∈ ws := by simp [ws]
    have hb (l : Nat) (hl : l ∈ ws) : l < n := by
      rcases List.mem_append.mp hl with ho | hj
      · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ho
        rw [List.getElem_ofFn] at he
        rw [← he]
        exact (old _).isLt
      · rcases List.mem_singleton.mp hj with rfl
        exact j.isLt
    have hnext (v : Valuation)
        (h : q.valid (fun i => v (old (q.index i)).val) = true) :
        q.valid (fun i => p.evaluate v (new (q.index i)).val) = true := by
      simp only [ev]
      cases hj : v j.val with
      | false =>
        have same : (fun i => xor (v (old (q.index i)).val) (mask (q.index i) && false)) =
            (fun i => v (old (q.index i)).val) := by
          funext i
          cases v (old (q.index i)).val <;> cases mask (q.index i) <;> rfl
        rw [same]
        exact h
      | true =>
        simpa using preserve q hq _ h
    obtain ⟨g,t,inv,cost⟩ := p.stateColumn ws hb
      (fun i => (old (q.index i)).val) (fun i => (new (q.index i)).val)
      (fun row => q.valid row = true) q.valid oldIn
      (fun i => avail (fun l => ws.contains l) (q.index i) (by simp [oldIn]) (by simp [jIn]))
      (fun i => fresh (q.index i)) hnext (fun row h => prior q hq row (by cases e : q.valid row <;> simp_all))
    have a : 2^q.arity ≤ 8 := Nat.pow_le_pow_right (by decide) q.small
    have wsSmall : ws.length ≤ 4 := by have := q.small; omega
    have b : 2^ws.length ≤ 16 := Nat.pow_le_pow_right (n := 2) (by decide) wsSmall
    have c : 7*(m-n)+3*q.arity+12 ≤ 35*r+21 := by omega
    refine ⟨g,t,inv,Nat.le_trans cost ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul a (Nat.mul_le_mul c b))
      (by unfold budget; omega)
  have batch (qs : List (ParityRule r)) (subset : ∀ q ∈ qs, q ∈ rules) :
      ∃ g, ∃ t : Trace (p.output f) g, (∀ q ∈ qs, q.Holds g new) ∧
        t.cost ≤ qs.length*budget := by
    induction qs with
    | nil => exact ⟨_,.nil,by simp,by simp [Trace.cost]⟩
    | cons q qs ih =>
      obtain ⟨g,t,h,tc⟩ := step q (subset _ (List.mem_cons_self ..))
      obtain ⟨k,u,h',uc⟩ := ih (fun z hz => subset z (List.mem_cons_of_mem _ hz))
      obtain ⟨out,v,inc,vc⟩ := u.rebase g t.keep
      refine ⟨out,t.thenDo v,?_,?_⟩
      · intro z hz row bad
        rcases List.mem_cons.mp hz with rfl | rest
        · exact v.keep _ (h row bad)
        · exact inc _ (h' _ rest row bad)
      · rw [Trace.costThen,vc,List.length_cons,Nat.add_mul]
        omega
  obtain ⟨g,t,haveAll,cost⟩ := batch rules (fun _ h => h)
  exact ⟨g,t,haveAll,cost⟩

theorem emitSharedColumn (old : Wiring r n) (j : Fin n) (mask : Fin r → Bool)
    (rules : List (ParityRule r))
    (prior : ∀ q ∈ rules, q.Holds f old)
    (preserve : ∀ q ∈ rules, q.Preserved mask) :
    ∃ m, ∃ p : Circuit n m, ∃ new : Wiring r m,
      m = n+5*r ∧
      (∀ v i, p.evaluate v (new i).val = xor (v (old i).val) (mask i && v j.val)) ∧
      (∀ i, ParityLaneFrame (p.output []) n m (old i).val j.val (mask i) (new i).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ q ∈ rules, q.Holds g new) ∧ t.cost ≤ rules.length * (128*(35*r+21)) := by
  obtain ⟨m,p,new,sz,fresh,ev,avail,framed⟩ := sharedParityColumn old j mask
  obtain ⟨g,t,inv,tc⟩ := emitSharedRules old j mask rules prior preserve p new sz fresh ev avail
  exact ⟨m,p,new,sz,ev,framed,g,t,inv,tc⟩

abbrev SharedCoordinate (r : Nat) := Nat × (Fin r → Bool)

def sharedScan (v : Valuation) (i : Fin r) (s : Bool) : List (SharedCoordinate r) → Bool
  | [] => s
  | (j,mask)::rest => sharedScan v i (xor s (mask i && v j)) rest

theorem sharedScanCongr (i : Fin r) (s : Bool) (xs : List (SharedCoordinate r))
    (same : ∀ x ∈ xs, v x.1 = w x.1) :
    sharedScan v i s xs = sharedScan w i s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,mask⟩ := x
    have h := same (j,mask) (List.mem_cons_self ..)
    simp only [sharedScan,h]
    exact ih _ (fun x hx => same x (List.mem_cons_of_mem _ hx))

/-- A whole network scan. Per coordinate, each lane is allocated once,
    and each local proof case-splits on at most four wire IDs. -/
theorem emitSharedParity (xs : List (SharedCoordinate r))
    (bounded : ∀ x ∈ xs, x.1 < n) (seed : Wiring r n)
    (rules : List (ParityRule r))
    (prior : ∀ q ∈ rules, q.Holds f seed)
    (preserve : ∀ x ∈ xs, ∀ q ∈ rules, q.Preserved x.2) :
    ∃ m, ∃ p : Circuit n m, ∃ last : Wiring r m,
      m = n+xs.length*(5*r) ∧
      (∀ v i, p.evaluate v (last i).val = sharedScan v i (v (seed i).val) xs) ∧
      (∀ i, ParityLaneScan (p.output []) n m (seed i).val
        (xs.map fun x => (x.1,x.2 i)) (last i).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ q ∈ rules, q.Holds g last) ∧
        t.cost ≤ xs.length*(rules.length*(128*(35*r+21))) := by
  induction xs generalizing n f with
  | nil => exact ⟨n,.stop,seed,by simp,by intros; rfl,fun _ => .nil,_,.nil,prior,by simp [Trace.cost]⟩
  | cons x xs ih =>
    obtain ⟨j,mask⟩ := x
    obtain ⟨mid,p,next,sz,ev,frames,g,t,inv,tc⟩ :=
      emitSharedColumn seed ⟨j,bounded _ (List.mem_cons_self ..)⟩ mask rules prior
        (preserve _ (List.mem_cons_self ..))
    have hb (x : SharedCoordinate r) (hx : x ∈ xs) := bounded x (List.mem_cons_of_mem _ hx)
    obtain ⟨m,q,last,sz',ev',frames',h,u,inv',uc⟩ := ih
      (fun x hx => by have := hb x hx; omega) next inv
      (fun x hx => preserve x (List.mem_cons_of_mem _ hx))
    let gates := q.output (p.output f)
    obtain ⟨stem,s,inc,sc⟩ := t.rebase gates (q.keep _)
    obtain ⟨out,z,inc',zc⟩ := u.rebase stem (q.outputSub _ _ _ s.keep inc)
    let all := p.thenDo q
    have eq : all.output f = gates := p.outputThen q f
    refine ⟨m,all,last,?_,?_,?_,out,eq.symm ▸ s.thenDo z,
      fun rule hr row bad => inc' _ (inv' rule hr row bad),?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    · intro v i
      rw [show all.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v,ev',ev]
      exact sharedScanCongr i _ xs (fun x hx => p.evaluateBelow v (hb x hx))
    · intro i
      change ParityLaneScan (all.output []) n m (seed i).val
        ((j,mask i)::(xs.map fun x => (x.1,x.2 i))) (last i).val
      rw [show all.output [] = q.output (p.output []) from p.outputThen q []]
      have up : mid ≤ m := by omega
      have low : n ≤ mid := by omega
      exact .cons ((frames i).transport (q.keep _) (Nat.le_refl _) up)
        ((frames' i).transport (q.outputMonotone (fun _ h => by simp at h)) low (Nat.le_refl _))
    · have same :
          (eq.symm ▸ s.thenDo z : Trace (all.output f) out).cost = (s.thenDo z).cost := by
        generalize s.thenDo z = tr
        generalize all.output f = other at eq ⊢
        subst other
        rfl
      rw [same,Trace.costThen,sc,zc,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

/-- Initialize every invariant from the actual constant literals. -/
theorem seedSharedParity (seed : Wiring r n) (bits : Fin r → Bool)
    (rules : List (ParityRule r))
    (units : ∀ i, [((seed i).val,bits i)] ∈ f)
    (valid : ∀ q ∈ rules, q.valid (fun i => bits (q.index i)) = true) :
    ∃ g, ∃ t : Trace f g, (∀ q ∈ rules, q.Holds g seed) ∧ t.cost ≤ 8*rules.length := by
  have single (q : ParityRule r) (hq : q ∈ rules) :
      ∃ g, ∃ t : Trace f g, q.Holds g seed ∧ t.cost ≤ 8 := by
    let rows := (boolRows q.arity).filter (fun row => !q.valid row)
    let cs := rows.map (forbidState (fun i => (seed (q.index i)).val))
    have one (c : Clause) (hc : c ∈ cs) :
        ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 1 := by
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hc
      have bad : q.valid row = false := by simpa using (List.mem_filter.mp hr).2
      have diff : ∃ i, bits (q.index i) ≠ row i := by
        apply Classical.byContradiction
        intro none
        have same : (fun i => bits (q.index i)) = row := by
          funext i
          exact Classical.byContradiction (fun h => none ⟨i,h⟩)
        have h := valid q hq
        rw [same,bad] at h
        contradiction
      obtain ⟨i,hi⟩ := diff
      have bit : bits (q.index i) = !row i := by
        generalize bits (q.index i) = x at hi ⊢
        generalize row i = y at hi ⊢
        cases x <;> cases y <;> simp_all
      have mem : ((seed (q.index i)).val,bits (q.index i)) ∈
          forbidState (fun i => (seed (q.index i)).val) row := by
        rw [bit]
        apply List.mem_iff_getElem.mpr
        exact ⟨i.val,by simp [forbidState],by simp [forbidState]⟩
      exact ⟨_,.weak (units _) (fun l hl => List.mem_singleton.mp hl ▸ mem) .nil,by simp,Nat.le_refl _⟩
    obtain ⟨g,t,h,tc⟩ := deriveBatch f cs 1 one
    have hlen : cs.length ≤ 8 := by
      have hlen : rows.length ≤ 2^q.arity := by
        rw [← boolRowsLength]
        exact List.length_filter_le _ _
      have hq' : 2^q.arity ≤ 8 := Nat.pow_le_pow_right (by decide) q.small
      simpa [cs] using Nat.le_trans hlen hq'
    refine ⟨g,t,?_,by omega⟩
    intro row bad
    exact h _ (List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨boolRowsComplete row,by simp [bad]⟩,rfl⟩)
  have batch (qs : List (ParityRule r)) (subset : ∀ q ∈ qs, q ∈ rules) :
      ∃ g, ∃ t : Trace f g, (∀ q ∈ qs, q.Holds g seed) ∧ t.cost ≤ 8*qs.length := by
    induction qs with
    | nil => exact ⟨_,.nil,by simp,by simp [Trace.cost]⟩
    | cons q qs ih =>
      obtain ⟨g,t,h,tc⟩ := single q (subset _ (List.mem_cons_self ..))
      obtain ⟨k,u,h',uc⟩ := ih (fun z hz => subset z (List.mem_cons_of_mem _ hz))
      obtain ⟨out,v,inc,vc⟩ := u.rebase g t.keep
      refine ⟨out,t.thenDo v,?_,?_⟩
      · intro z hz row bad
        rcases List.mem_cons.mp hz with rfl | rest
        · exact v.keep _ (h row bad)
        · exact inc _ (h' _ rest row bad)
      · rw [Trace.costThen,vc,List.length_cons,Nat.mul_add]
        omega
  exact batch rules (fun _ h => h)

end HittingXor.ER
