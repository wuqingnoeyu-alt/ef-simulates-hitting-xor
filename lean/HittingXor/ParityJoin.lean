import HittingXor.ParityGates
import HittingXor.CommutativityGates
import HittingXor.GuardedWitness

namespace HittingXor.ER

theorem Circuit.availableThen (p : Circuit n m) (q : Circuit m k) (a : Nat → Bool) :
    (p.thenDo q).available a = q.available (p.available a) := by
  induction p generalizing a with
  | stop => rfl
  | gate _ _ _ _ _ ih => exact ih q _

private theorem fin4Cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private def widen (h : n ≤ m) (i : Fin n) : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

private theorem parityGap (old : Wiring 3 base) (j : Fin base) (a b : Bool) :
    (parityInstance old j a b).finish = base+15 := by
  have h := (parityColumn a b).instantiateSize (columnWires old j)
  change (parityInstance old j a b).finish+4 = base+19 at h
  omega

private theorem stateInputs (old : Wiring 3 base) (j : Fin base)
    (known : Nat → Bool) (h : ∀ i, known (old i).val = true) (hj : known j.val = true) :
    KnownTransfer (columnWires old j) (fun _ => true) known := by
  intro i _
  rcases fin4Cases i with rfl | rfl | rfl | rfl
  · exact h 0
  · exact h 1
  · exact h 2
  · exact hj

private theorem parityAvailable (old : Wiring 3 base) (j : Fin base) (a b : Bool)
    (known : Nat → Bool) (h : ∀ i, known (old i).val = true) (hj : known j.val = true)
    (i : Fin 3) :
    (parityInstance old j a b).circuit.available known (nextParity (parityInstance old j a b) i).val = true := by
  apply (parityColumn a b).instantiateAvailable _ (stateInputs old j known h hj)
  have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases hs with h | h | h
  · have e : i = 0 := Fin.ext h
    subst i; cases a <;> cases b <;> decide
  · have e : i = 1 := Fin.ext h
    subst i; cases a <;> cases b <;> decide
  · have e : i = 2 := Fin.ext h
    subst i; cases a <;> cases b <;> decide

private theorem parityFresh (old : Wiring 3 base) (j : Fin base) (a b : Bool) (i : Fin 3) :
    base ≤ (nextParity (parityInstance old j a b) i).val := by
  apply (parityColumn a b).instantiateFreshOutput
  unfold parityOut
  split <;> try decide
  split <;> decide

set_option maxHeartbeats 1000000 in
/-- Generate equality between the sum slot of the first affine pair and
    the left slot of the second pair. Both are actual independently
    allocated circuits; only the previous column's equality is reused. -/
theorem parityJoinColumn (u v : Wiring 3 base) (j : Fin base) (a b c : Bool)
    (prior : EqIn f (u 0).val (v 1).val) :
    let p := parityInstance u j a b
    let le : base ≤ p.finish := by change base ≤ (parityInstance u j a b).finish; rw [parityGap]; omega
    let q := parityInstance (fun i => widen le (v i)) (widen le j) (xor a b) c
    let run := p.circuit.thenDo q.circuit
    ∃ g, ∃ t : Trace (run.output f) g,
      EqIn g (nextParity p 0).val (nextParity q 1).val ∧ t.cost ≤ 58368 := by
  dsimp only
  let p := parityInstance u j a b
  have le : base ≤ p.finish := by change base ≤ (parityInstance u j a b).finish; rw [parityGap]; omega
  let q := parityInstance (fun i => widen le (v i)) (widen le j) (xor a b) c
  let run := p.circuit.thenDo q.circuit
  let xs := [(u 0).val,(u 1).val,(u 2).val,(v 0).val,(v 1).val,(v 2).val,j.val]
  have fin3Cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
    rcases hs with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  let kn := fun x => xs.contains x
  have uIn (i : Fin 3) : (u i).val ∈ xs := by rcases fin3Cases i with rfl | rfl | rfl <;> simp [xs]
  have vIn (i : Fin 3) : (v i).val ∈ xs := by rcases fin3Cases i with rfl | rfl | rfl <;> simp [xs]
  have jIn : j.val ∈ xs := by simp [xs]
  have bound (k : Nat) (hk : k ∈ xs) : k < base := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (u 0).isLt
    · exact (u 1).isLt
    · exact (u 2).isLt
    · exact (v 0).isLt
    · exact (v 1).isLt
    · exact (v 2).isLt
    · exact j.isLt
  let l := (nextParity p 0).val
  let r := (nextParity q 1).val
  have hl : base ≤ l := parityFresh u j a b 0
  have hr : base ≤ r := Nat.le_trans le (parityFresh _ _ _ _ 1)
  have kp (k : Fin base) : p.circuit.available kn k.val = kn k.val :=
    p.circuit.availableBelow kn k.isLt
  have lp : p.circuit.available kn l = true :=
    parityAvailable u j a b kn (fun i => by simp [kn,uIn]) (by simp [kn,jIn]) 0
  have al : run.available kn l = true := by
    rw [Circuit.availableThen, q.circuit.availableBelow _ (nextParity p 0).isLt]
    exact lp
  have ar : run.available kn r = true := by
    rw [Circuit.availableThen]
    apply parityAvailable
    · intro i
      change p.circuit.available kn (v i).val = true
      rw [kp]
      simp [kn,vIn]
    · change p.circuit.available kn j.val = true
      rw [kp]
      simp [kn,jIn]
  have equalOut (rho : Valuation) (he : rho (u 0).val = rho (v 1).val) :
      run.evaluate rho l = run.evaluate rho r := by
    change (p.circuit.thenDo q.circuit).evaluate rho _ = _
    rw [Circuit.evaluateThen, q.circuit.evaluateBelow _ (nextParity p 0).isLt]
    rw [show p.circuit.evaluate rho l = _ from parityInstanceBits u j a b rho 0]
    have hq := parityInstanceBits (fun i => widen le (v i)) (widen le j) (xor a b) c (p.circuit.evaluate rho) 1
    change q.circuit.evaluate (p.circuit.evaluate rho) r =
      xor (p.circuit.evaluate rho (v 1).val) (parityMask (xor a b) c 1 && p.circuit.evaluate rho j.val) at hq
    rw [hq,p.circuit.evaluateBelow _ (v 1).isLt,p.circuit.evaluateBelow _ j.isLt,he]
    rfl
  have one (s : Bool) : ∃ g, ∃ t : Trace (run.output f) g,
      equalClause l r s ∈ g ∧ t.cost ≤ 29184 := by
    let goal := equalClause l r s
    have table (rho : Valuation) : run.closesLocal f kn rho goal 2 := by
      by_cases same : rho (u 0).val = rho (v 1).val
      · have eq := equalOut rho same
        by_cases hs : run.evaluate rho l = s
        · exact Or.inl ⟨l,hl,al,by simp [goal,equalClause,hs]⟩
        · have hneg : run.evaluate rho r = !s := by
            rw [← eq]
            cases h₁ : run.evaluate rho l <;> cases s <;> simp_all
          exact Or.inl ⟨r,hr,ar,by simp [goal,equalClause,hneg]⟩
      · let rs := rho (v 1).val
        have neq : rho (u 0).val = !rs := by
          change rho (u 0).val ≠ rs at same
          generalize rho (u 0).val = left at same ⊢
          revert same
          cases left <;> cases rs <;> decide
        refine Or.inr ⟨equalClause (u 0).val (v 1).val rs,prior rs,by simp [equalClause],?_⟩
        intro lit hm
        simp only [equalClause,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl
        · change run.available kn (u 0).val = true ∧ run.evaluate rho (u 0).val = !rs
          rw [run.availableBelow _ (u 0).isLt,run.evaluateBelow _ (u 0).isLt]
          simp [kn,uIn,neq]
        · change run.available kn (v 1).val = true ∧ run.evaluate rho (v 1).val = !!rs
          rw [run.availableBelow _ (v 1).isLt,run.evaluateBelow _ (v 1).isLt]
          simp [kn,vIn,rs]
    obtain ⟨g,t,hm,sz⟩ := run.emitLocalFrom xs bound table
    have e₁ : p.finish = base+15 := parityGap u j a b
    have e₂ : q.finish = p.finish+15 := parityGap _ _ _ _
    have gap : q.finish-base = 30 := by omega
    have len : xs.length = 7 := by simp [xs]
    rw [gap,len] at sz
    exact ⟨g,t,hm,by omega⟩
  obtain ⟨mid,t,hfalse,hcost⟩ := one false
  obtain ⟨m,u',htrue,ucost⟩ := one true
  obtain ⟨g,v',inc,vcost⟩ := u'.rebase mid t.keep
  refine ⟨g,t.thenDo v',?_,?_⟩
  · intro s
    cases s
    · exact v'.keep _ hfalse
    · exact inc _ htrue
  · rw [Trace.costThen,vcost]
    omega

/-- The two XOR invariants and their syntactic join. -/
def JoinedParity (f : Cnf) (u v : Wiring 3 base) : Prop :=
  XorIn f (fun i => (u i).val) ∧ XorIn f (fun i => (v i).val) ∧
    EqIn f (u 0).val (v 1).val

private theorem JoinedParity.mono (h : JoinedParity f u v) (inc : ∀ c ∈ f, c ∈ g) :
    JoinedParity g u v :=
  ⟨fun row bad => inc _ (h.1 row bad),fun row bad => inc _ (h.2.1 row bad),
    fun bit => inc _ (h.2.2 bit)⟩

private theorem joinPairColumn (u v : Wiring 3 base) (j : Fin base) (a b c : Bool)
    (prior : JoinedParity f u v) :
    ∃ finish, ∃ circuit : Circuit base finish, ∃ nextU nextV : Wiring 3 finish,
      finish = base+30 ∧
      (∀ rho i, circuit.evaluate rho (nextU i).val =
        xor (rho (u i).val) (parityMask a b i && rho j.val) ∧
        circuit.evaluate rho (nextV i).val =
        xor (rho (v i).val) (parityMask (xor a b) c i && rho j.val)) ∧
      ∃ g, ∃ t : Trace (circuit.output f) g,
        JoinedParity g nextU nextV ∧ t.cost ≤ 90624 := by
  let p := parityInstance u j a b
  have le : base ≤ p.finish := by change base ≤ (parityInstance u j a b).finish; rw [parityGap]; omega
  let wu : Wiring 3 p.finish := fun i => widen le (v i)
  let jj := widen le j
  let q := parityInstance wu jj (xor a b) c
  let circuit := p.circuit.thenDo q.circuit
  have he := p.circuit.outputThen q.circuit f
  let whole := q.circuit.output (p.circuit.output f)
  obtain ⟨l,lt,ll,lc⟩ := parityColumnAdvance u j a b prior.1
  have rightInitial : XorIn (p.circuit.output f) (fun i => (wu i).val) :=
    fun row h => p.circuit.keep f _ (prior.2.1 row h)
  obtain ⟨r,rt,rr,rc⟩ := parityColumnAdvance wu jj (xor a b) c rightInitial
  obtain ⟨m,mt,mkeep,mc⟩ := lt.rebase whole (q.circuit.keep _)
  obtain ⟨h,ht,hkeep,hc⟩ := rt.rebase m mt.keep
  obtain ⟨k,kt,kk,kc⟩ := parityJoinColumn u v j a b c prior.2.2
  have hwhole : ∀ cl ∈ circuit.output f, cl ∈ h := by
    intro cl hcl
    have hc' : cl ∈ whole := by
      change cl ∈ q.circuit.output (p.circuit.output f)
      rw [← he]
      exact hcl
    exact ht.keep _ (mt.keep _ hc')
  obtain ⟨out,last,joined,lastCost⟩ := kt.rebase h hwhole
  have sizeP : p.finish = base+15 := parityGap _ _ _ _
  have sizeQ : q.finish = p.finish+15 := parityGap _ _ _ _
  have leQ : p.finish ≤ q.finish := by omega
  refine ⟨q.finish,circuit,fun i => widen leQ (nextParity p i),nextParity q,
    by omega,?_,out,he.symm ▸ mt.thenDo (ht.thenDo last),?_,?_⟩
  · intro rho i
    rw [show circuit.evaluate rho = q.circuit.evaluate (p.circuit.evaluate rho)
      from p.circuit.evaluateThen q.circuit rho]
    constructor
    · change q.circuit.evaluate (p.circuit.evaluate rho) (nextParity p i).val = _
      rw [q.circuit.evaluateBelow _ (nextParity p i).isLt]
      exact parityInstanceBits u j a b rho i
    · rw [show q.circuit.evaluate (p.circuit.evaluate rho) (nextParity q i).val =
        xor (p.circuit.evaluate rho (v i).val)
          (parityMask (xor a b) c i && p.circuit.evaluate rho j.val)
        from parityInstanceBits wu jj (xor a b) c (p.circuit.evaluate rho) i]
      rw [p.circuit.evaluateBelow _ (v i).isLt,p.circuit.evaluateBelow _ j.isLt]
  · exact ⟨fun row bad => last.keep _ (ht.keep _ (mkeep _ (ll row bad))),
      fun row bad => last.keep _ (hkeep _ (rr row bad)),
      fun bit => joined _ (kk bit)⟩
  · have costId :
        (he.symm ▸ mt.thenDo (ht.thenDo last) : Trace (circuit.output f) out).cost =
          (mt.thenDo (ht.thenDo last)).cost := by
      generalize mt.thenDo (ht.thenDo last) = trace
      generalize circuit.output f = other at he ⊢
      subst other
      rfl
    rw [costId,Trace.costThen,Trace.costThen,mc,hc,lastCost]
    omega

/-- A coordinate and its three original input coefficients. -/
abbrev JoinedCoordinate := Nat × Bool × Bool × Bool

def joinedCoordinates (second : Bool) (xs : List JoinedCoordinate) : List ParityCoordinate :=
  xs.map fun (j,a,b,c) => if second then (j,xor a b,c) else (j,a,b)

private theorem scanInputs (p : Circuit base finish) (rho : Valuation) (i : Fin 3)
    (s : Bool) (xs : List JoinedCoordinate) (right : Bool)
    (small : ∀ x ∈ xs, x.1 < base) :
    parityScan (p.evaluate rho) i s (joinedCoordinates right xs) =
      parityScan rho i s (joinedCoordinates right xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,a,b,c⟩ := x
    have eq := p.evaluateBelow rho (small (j,a,b,c) (List.mem_cons_self ..))
    have next (z : JoinedCoordinate) (hz : z ∈ xs) := small z (List.mem_cons_of_mem _ hz)
    cases right <;> simp only [joinedCoordinates,List.map_cons,parityScan,eq,Bool.false_eq_true,
      if_false,if_true] <;> exact ih _ next

set_option maxHeartbeats 1100000 in
/-- Build the two adjacent row-addition circuits over arbitrary width.
    Output equality is an explicit resolution derivation, not a semantic
    premise identifying separately generated accumulator variables. -/
theorem emitJoinedParity (xs : List JoinedCoordinate)
    (bounded : ∀ x ∈ xs, x.1 < base) (u v : Wiring 3 base)
    (initial : JoinedParity f u v) :
    ∃ finish, ∃ p : Circuit base finish, ∃ lastU lastV : Wiring 3 finish,
      finish = base + 30*xs.length ∧
      (∀ rho i, p.evaluate rho (lastU i).val =
        parityScan rho i (rho (u i).val) (joinedCoordinates false xs) ∧
        p.evaluate rho (lastV i).val =
        parityScan rho i (rho (v i).val) (joinedCoordinates true xs)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        JoinedParity g lastU lastV ∧ t.cost ≤ 90624*xs.length := by
  induction xs generalizing base f with
  | nil => exact ⟨base,.stop,u,v,by simp,by intros; exact ⟨rfl,rfl⟩,f,.nil,initial,by simp [Trace.cost]⟩
  | cons x rest ih =>
    obtain ⟨id,a,b,c⟩ := x
    obtain ⟨mid,col,nU,nV,sz,one,g,t,kept,cost⟩ :=
      joinPairColumn u v ⟨id,bounded _ (List.mem_cons_self ..)⟩ a b c initial
    obtain ⟨finish,p,lastU,lastV,sz2,seen,g2,t2,h,rCost⟩ :=
      ih (fun y hy => by have := bounded y (List.mem_cons_of_mem _ hy); omega) nU nV kept
    let gates := p.output (col.output f)
    obtain ⟨g3,r,inc,rc⟩ := t.rebase gates (p.keep _)
    obtain ⟨out,s,inc2,sc⟩ := t2.rebase g3 (p.outputSub _ _ _ r.keep inc)
    let all := col.thenDo p
    have eq : all.output f = gates := col.outputThen p f
    refine ⟨finish,all,lastU,lastV,?_,?_,out,eq.symm ▸ r.thenDo s,h.mono inc2,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro rho i
      rw [show all.evaluate rho = p.evaluate (col.evaluate rho) from col.evaluateThen p rho]
      have hb (x : JoinedCoordinate) (hx : x ∈ rest) := bounded x (List.mem_cons_of_mem _ hx)
      obtain ⟨e₁,e₂⟩ := seen (col.evaluate rho) i
      obtain ⟨v₁,v₂⟩ := one rho i
      constructor
      · rw [e₁, v₁, scanInputs col rho i _ rest false hb]
        rfl
      · rw [e₂, v₂, scanInputs col rho i _ rest true hb]
        rfl
    · have costId : (eq.symm ▸ r.thenDo s : Trace (all.output f) out).cost =
          (r.thenDo s).cost := by
        generalize r.thenDo s = trace
        generalize all.output f = other at eq ⊢
        subst other
        rfl
      rw [costId,Trace.costThen,rc,sc]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega

/-- Carry one guarded accumulator fact across the actual emitted join. -/
def transportGuardedZero (guards : Clause) (u v : Nat)
    (link : EqIn f u v) (zero : (u,false) :: guards ∈ f) :
    Trace f (((v,false) :: guards) :: f) :=
  .res (s := true) (link true) zero .nil

/-- Consume the two generated local relations with the exact same guard.
    The middle step transports the first result to the second input wire. -/
theorem joinedGuardedZeros (guards : Clause) (u v : Wiring 3 base)
    (linked : JoinedParity f u v)
    (seed : ((u 1).val,false) :: guards ∈ f)
    (first : ((u 2).val,false) :: guards ∈ f)
    (second : ((v 2).val,false) :: guards ∈ f) :
    ∃ g, ∃ t : Trace f g, ((v 0).val,false) :: guards ∈ g ∧
      t.cost ≤ 12*guards.length+25 := by
  obtain ⟨mid,t,zero,tc⟩ := guardedXorZero guards (u 1).val (u 2).val (u 0).val
    seed first (parityZeroClause _ linked.1)
  let pass := transportGuardedZero guards (u 0).val (v 1).val
    (fun bit => t.keep _ (linked.2.2 bit)) zero
  obtain ⟨out,s,last,sc⟩ := guardedXorZero guards (v 1).val (v 2).val (v 0).val
    (List.mem_cons_self ..) (pass.keep _ (t.keep _ second))
    (pass.keep _ (t.keep _ (parityZeroClause _ linked.2.1)))
  refine ⟨out,t.thenDo (pass.thenDo s),last,?_⟩
  rw [Trace.costThen,Trace.costThen]
  change t.cost + (1+s.cost) ≤ _
  omega

/-- Initialize both pair invariants and their join from the known RHS units,
    rather than supplying any pre-derived equivalence clauses. -/
theorem joinedParitySeed (u v : Wiring 3 base) (a b c : Bool)
    (lu : ∀ i, [((u i).val,parityMask a b i)] ∈ f)
    (rv : ∀ i, [((v i).val,parityMask (xor a b) c i)] ∈ f) :
    ∃ g, ∃ t : Trace f g, JoinedParity g u v ∧ t.cost ≤ 18 := by
  have check (x y : Bool) : xorState (parityMask x y) = true := by
    cases x <;> cases y <;> rfl
  obtain ⟨mid,t,left,tc⟩ := paritySeed (fun i => (u i).val) _ (check a b) lu
  obtain ⟨stem,s,right,sc⟩ := paritySeed (fun i => (v i).val) _
    (check (xor a b) c) (fun i => t.keep _ (rv i))
  let x := (u 0).val
  let y := (v 1).val
  let bit := xor a b
  have hL : [(x,bit)] ∈ stem := s.keep _ (t.keep _ (lu 0))
  have hR : [(y,bit)] ∈ stem := s.keep _ (t.keep _ (rv 1))
  have sub (sign : Bool) : ∃ l : Lit, [l] ∈ stem ∧ l ∈ equalClause x y sign := by
    by_cases same : sign = bit
    · exact ⟨(x,bit),hL,by simp [equalClause,same]⟩
    · have opp : bit = !sign := by
        revert same
        change sign ≠ (a ^^ b) → (a ^^ b) = !sign
        cases sign <;> cases a <;> cases b <;> decide
      exact ⟨(y,bit),hR,by simp [equalClause,opp]⟩
  obtain ⟨z,hz,zSub⟩ := sub false
  obtain ⟨w,hw,wSub⟩ := sub true
  let out := equalClause x y true :: equalClause x y false :: stem
  have subset (l k : Lit) (h : l ∈ [k]) : l = k := List.mem_singleton.mp h
  let trace : Trace stem out :=
    .weak hz (fun l h => subset l z h ▸ zSub)
      (.weak (List.mem_cons_of_mem _ hw) (fun l h => subset l w h ▸ wSub) .nil)
  refine ⟨out,t.thenDo (s.thenDo trace),?_,?_⟩
  · refine ⟨fun r h => trace.keep _ (s.keep _ (left r h)),
      fun r h => trace.keep _ (right r h),?_⟩
    intro sign
    cases sign <;> simp [out,x,y]
  · rw [Trace.costThen,Trace.costThen]
    change t.cost+s.cost+2 ≤ _
    omega


end HittingXor.ER
