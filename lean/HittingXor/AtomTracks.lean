import HittingXor.SharedParity

namespace HittingXor.ER

/-- A row lane whose nonzero coefficients refer only to one raw input
    wire. The conditional clause uses that original ID, not an alias. -/
structure AtomTrack (r : Nat) where
  lane : Fin r
  input : Nat
  rhs : Bool

def AtomTrack.clause (a : AtomTrack r) (wire : Nat) (odd bit : Bool) : Clause :=
  [(wire,xor a.rhs (odd && bit)),(a.input,!bit)]

def AtomTrack.Holds (a : AtomTrack r) (f : Cnf) (w : Wiring r n) (odd : Bool) : Prop :=
  ∀ bit, a.clause (w a.lane).val odd bit ∈ f

def AtomTrack.scan (a : AtomTrack r) (odd : Bool) : List (SharedCoordinate r) → Bool
  | [] => odd
  | x::xs => a.scan (xor odd (x.2 a.lane)) xs

private theorem trackXor (rhs odd mask b : Bool) :
    xor (xor rhs (odd && b)) (mask && b) = xor rhs ((xor odd mask) && b) := by
  cases rhs <;> cases odd <;> cases mask <;> cases b <;> rfl

private theorem emitTrackColumn (p : Circuit n m) (w : Wiring r n) (new : Wiring r m)
    (j : Fin n) (mask : Fin r → Bool) (sz : m = n+5*r)
    (fresh : ∀ i, n ≤ (new i).val)
    (ev : ∀ v i, p.evaluate v (new i).val = xor (v (w i).val) (mask i && v j.val))
    (avail : ∀ k i, k (w i).val = true → k j.val = true → p.available k (new i).val = true)
    (a : AtomTrack r) (small : a.input < n) (supports : mask a.lane = true → j.val = a.input)
    (odd : Bool) (prev : a.Holds f w odd) (bit : Bool) :
    ∃ g, ∃ t : Trace (p.output f) g,
      a.clause (new a.lane).val (xor odd (mask a.lane)) bit ∈ g ∧ t.cost ≤ 4*(35*r+18) := by
  let ws := [(w a.lane).val,j.val]
  let kn := fun x => (x == a.input) || ws.contains x
  let goal := a.clause (new a.lane).val (xor odd (mask a.lane)) bit
  have raw : kn a.input = true := by simp [kn]
  have old : kn (w a.lane).val = true := by simp [kn,ws]
  have inp : kn j.val = true := by simp [kn,ws]
  have wb (i : Nat) (hi : i ∈ ws) : i < n := by
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact (w a.lane).isLt
    · exact j.isLt
  have table (v : Valuation) (vRaw : v a.input = bit) :
      p.closesLocal f kn v goal 2 := by
    let want := xor a.rhs (odd && bit)
    by_cases h : v (w a.lane).val = want
    · have eqj : (mask a.lane && v j.val) = (mask a.lane && bit) := by
        cases e : mask a.lane with
        | false => rfl
        | true => rw [supports e,vRaw]
      have e := ev v a.lane
      rw [h,eqj] at e
      change p.evaluate v (new a.lane).val = xor (xor a.rhs (odd && bit)) (mask a.lane && bit) at e
      rw [trackXor] at e
      exact Or.inl ⟨(new a.lane).val,fresh a.lane,avail kn a.lane old inp,
        by simp [goal,AtomTrack.clause,e]⟩
    · have neg : v (w a.lane).val = !want := by
        generalize v (w a.lane).val = u at h ⊢
        revert h
        cases want <;> cases u <;> decide
      refine Or.inr ⟨a.clause (w a.lane).val odd bit,prev bit,by simp [AtomTrack.clause],?_⟩
      intro l hl
      simp only [AtomTrack.clause,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · change p.available kn (w a.lane).val = true ∧
          p.evaluate v (w a.lane).val = !want
        rw [p.availableBelow _ (w a.lane).isLt,p.evaluateBelow _ (w a.lane).isLt]
        exact ⟨old,neg⟩
      · change p.available kn a.input = true ∧ p.evaluate v a.input = !!bit
        rw [p.availableBelow _ small,p.evaluateBelow _ small]
        simpa [vRaw] using raw
  obtain ⟨g,t,hm,cost⟩ := p.emitLocalPinned ws wb ⟨a.input,small⟩ bit
    (by simp [goal,AtomTrack.clause]) table
  simp only [ws,List.length_cons,List.length_nil] at cost
  have szGap : m-n = 5*r := by omega
  rw [szGap] at cost
  exact ⟨g,t,hm,by omega⟩

private theorem emitTrackBatch (p : Circuit n m) (w : Wiring r n) (new : Wiring r m)
    (j : Fin n) (mask : Fin r → Bool) (sz : m = n+5*r)
    (fresh : ∀ i, n ≤ (new i).val)
    (ev : ∀ v i, p.evaluate v (new i).val = xor (v (w i).val) (mask i && v j.val))
    (avail : ∀ k i, k (w i).val = true → k j.val = true → p.available k (new i).val = true)
    (tracks : List (AtomTrack r)) (phase : AtomTrack r → Bool)
    (small : ∀ a ∈ tracks, a.input < n)
    (supports : ∀ a ∈ tracks, mask a.lane = true → j.val = a.input)
    (prev : ∀ a ∈ tracks, a.Holds f w (phase a)) :
    ∃ g, ∃ t : Trace (p.output f) g,
      (∀ a ∈ tracks, a.Holds g new (xor (phase a) (mask a.lane))) ∧
      t.cost ≤ tracks.length*(8*(35*r+18)) := by
  induction tracks with
  | nil => exact ⟨_,.nil,by simp,by simp [Trace.cost]⟩
  | cons a as ih =>
    have one (bit : Bool) := emitTrackColumn p w new j mask sz fresh ev avail a
      (small a (List.mem_cons_self ..)) (supports a (List.mem_cons_self ..)) (phase a)
      (prev a (List.mem_cons_self ..)) bit
    obtain ⟨f0,t,c0,tc⟩ := one false
    obtain ⟨_,s,c1,sc⟩ := one true
    obtain ⟨f1,u,inc,uc⟩ := s.rebase f0 t.keep
    obtain ⟨_,v,hv,vc⟩ := ih (fun z hz => small z (List.mem_cons_of_mem _ hz))
      (fun z hz => supports z (List.mem_cons_of_mem _ hz))
      (fun z hz => prev z (List.mem_cons_of_mem _ hz))
    obtain ⟨g,q,keep,qc⟩ := v.rebase f1 (fun c hc => u.keep _ (t.keep _ hc))
    refine ⟨g,t.thenDo (u.thenDo q),?_,?_⟩
    · intro z hz b
      rcases List.mem_cons.mp hz with rfl | rem
      · cases b
        · exact q.keep _ (u.keep _ c0)
        · exact q.keep _ (inc _ c1)
      · exact keep _ (hv z rem b)
    · rw [Trace.costThen,Trace.costThen,uc,qc,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

/-- Emit conditional seed units by weakening the actual RHS unit. -/
theorem seedAtomTracks (w : Wiring r n) (tracks : List (AtomTrack r))
    (units : ∀ a ∈ tracks, [((w a.lane).val,a.rhs)] ∈ f) :
    ∃ g, ∃ t : Trace f g, (∀ a ∈ tracks, a.Holds g w false) ∧ t.cost ≤ 2*tracks.length := by
  induction tracks with
  | nil => exact ⟨_,.nil,by simp,by simp [Trace.cost]⟩
  | cons a as ih =>
    let c0 := a.clause (w a.lane).val false false
    let c1 := a.clause (w a.lane).val false true
    have sub (bit : Bool) : ∀ l ∈ [((w a.lane).val,a.rhs)],
        l ∈ a.clause (w a.lane).val false bit := by
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      unfold AtomTrack.clause
      generalize a.rhs = b
      cases b <;> cases bit <;> simp
    have h := units a (List.mem_cons_self ..)
    let t : Trace f (c1::c0::f) := .weak (b := c0) h (sub false)
      (.weak (b := c1) (List.mem_cons_of_mem _ h) (sub true) .nil)
    obtain ⟨_,s,has,sc⟩ := ih (fun z hz => units z (List.mem_cons_of_mem _ hz))
    obtain ⟨g,u,inc,uc⟩ := s.rebase (c1::c0::f) t.keep
    refine ⟨g,t.thenDo u,?_,?_⟩
    · intro z hz b
      rcases List.mem_cons.mp hz with rfl | rem
      · cases b
        · exact u.keep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact u.keep _ (List.mem_cons_self ..)
      · exact inc _ (has z rem b)
    · rw [Trace.costThen,uc,List.length_cons,Nat.mul_add]
      change 2+s.cost ≤ _
      omega

/-- A scan emitting both kinds of invariants from the very same gates:
    the original affine rules and local bridges to raw input wires. -/
theorem emitTrackedParity (xs : List (SharedCoordinate r))
    (bounded : ∀ x ∈ xs, x.1 < n) (seed : Wiring r n)
    (rules : List (ParityRule r))
    (prior : ∀ q ∈ rules, q.Holds f seed)
    (preserve : ∀ x ∈ xs, ∀ q ∈ rules, q.Preserved x.2)
    (tracks : List (AtomTrack r)) (phase : AtomTrack r → Bool)
    (small : ∀ a ∈ tracks, a.input < n)
    (support : ∀ x ∈ xs, ∀ a ∈ tracks, x.2 a.lane = true → x.1 = a.input)
    (preTrack : ∀ a ∈ tracks, a.Holds f seed (phase a)) :
    let budget := rules.length*(128*(35*r+21))+tracks.length*(8*(35*r+18))
    ∃ m, ∃ p : Circuit n m, ∃ last : Wiring r m,
      m = n+xs.length*(5*r) ∧
      (∀ v i, p.evaluate v (last i).val = sharedScan v i (v (seed i).val) xs) ∧
      (∀ i, ParityLaneScan (p.output []) n m (seed i).val
        (xs.map fun x => (x.1,x.2 i)) (last i).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ q ∈ rules, q.Holds g last) ∧
        (∀ a ∈ tracks, a.Holds g last (a.scan (phase a) xs)) ∧ t.cost ≤ xs.length*budget := by
  dsimp only
  induction xs generalizing n f phase with
  | nil => exact ⟨n,.stop,seed,by simp,by intros; rfl,fun _ => .nil,_,.nil,prior,preTrack,by simp [Trace.cost]⟩
  | cons x xs ih =>
    obtain ⟨j,mask⟩ := x
    let j' : Fin n := ⟨j,bounded _ (List.mem_cons_self ..)⟩
    obtain ⟨mid,p,next,sz,fresh,ev,avail,frames⟩ := sharedParityColumn seed j' mask
    obtain ⟨g,t,inv,tc⟩ := emitSharedRules seed j' mask rules prior
      (preserve _ (List.mem_cons_self ..)) p next sz fresh ev avail
    obtain ⟨h,u,uInv,uc⟩ := emitTrackBatch p seed next j' mask sz fresh ev avail tracks phase small
      (support _ (List.mem_cons_self ..)) preTrack
    obtain ⟨head,v,inc,vc⟩ := u.rebase g t.keep
    have hb (x : SharedCoordinate r) (hx : x ∈ xs) := bounded x (List.mem_cons_of_mem _ hx)
    obtain ⟨m,q,last,sz',ev',traceFrames,out,z,inv',track',zc⟩ := ih
      (fun x hx => by have := hb x hx; omega) next
      (fun rule mem row bad => v.keep _ (inv rule mem row bad))
      (fun x hx => preserve x (List.mem_cons_of_mem _ hx))
      (fun a => xor (phase a) (mask a.lane))
      (fun a ha => by have := small a ha; omega)
      (fun x hx => support x (List.mem_cons_of_mem _ hx))
      (fun a ha b => inc _ (uInv a ha b))
    let defs := q.output (p.output f)
    obtain ⟨stem,A,aInc,ac⟩ := (t.thenDo v).rebase defs (q.keep _)
    obtain ⟨final,B,bInc,bc⟩ := z.rebase stem (q.outputSub _ _ _ A.keep aInc)
    let all := p.thenDo q
    have eq : all.output f = defs := p.outputThen q f
    refine ⟨m,all,last,?_,?_,?_,final,eq.symm ▸ A.thenDo B,
      fun rule hr row bad => bInc _ (inv' rule hr row bad),
      fun a ha b => bInc _ (track' a ha b),?_⟩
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
        ((traceFrames i).transport (q.outputMonotone (fun _ h => by simp at h)) low (Nat.le_refl _))
    · have castCost (x y : Cnf) (h : x = y) (t : Trace y final) :
          (h.symm ▸ t : Trace x final).cost = t.cost := by cases h; rfl
      rw [castCost _ _ eq,Trace.costThen,ac,bc,Trace.costThen,vc]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem AtomTrack.scanNone (a : AtomTrack r) (xs : List (SharedCoordinate r)) (s : Bool)
    (h : (xs.filter (fun x => x.2 a.lane)).length = 0) : a.scan s xs = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    have mask : x.2 a.lane = false := by
      cases b : x.2 a.lane <;> simp_all
    rw [AtomTrack.scan,mask]
    have eq : xor s false = s := by cases s <;> rfl
    rw [eq]
    exact ih _ (by simpa [mask] using h)

theorem AtomTrack.scanOnce (a : AtomTrack r) (xs : List (SharedCoordinate r)) (s : Bool)
    (h : (xs.filter (fun x => x.2 a.lane)).length = 1) : a.scan s xs = xor s true := by
  induction xs generalizing s with
  | nil => simp at h
  | cons x rest ih =>
    rw [AtomTrack.scan]
    cases mask : x.2 a.lane with
    | false =>
      have eq : xor s false = s := by cases s <;> rfl
      rw [eq]
      exact ih _ (by simpa [mask] using h)
    | true =>
      have hz : (rest.filter (fun x => x.2 a.lane)).length = 0 := by simpa [mask] using h
      exact a.scanNone rest _ hz

end HittingXor.ER
