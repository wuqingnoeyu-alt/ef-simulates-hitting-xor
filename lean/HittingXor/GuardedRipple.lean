import HittingXor.RegroupWiring

namespace HittingXor.ER

-- A relation directly on a realized ripple proof retains the local ID layout
-- even though two ripple proofs may share only an output list.
inductive SafeRipple (f : Cnf) (conds : Clause) :
    Nat → List (Nat × Nat) → List Nat → Nat → Prop
  | nil : SafeRipple f conds c [] [] c
  | cons (ids : Nat → Nat) :
      posAdder.Realized f ids →
      (∀ j, 3 ≤ j → j < 14 → ∀ d ∈ conds, d.1 ≠ ids j) →
      SafeRipple f conds (ids 13) xs ys carry →
      SafeRipple f conds (ids 2) ((ids 0,ids 1)::xs) (ids 12::ys) carry

theorem SafeRipple.mono (p : SafeRipple f conds seed xs out last)
    (keep : ∀ c ∈ f, c ∈ g) : SafeRipple g conds seed xs out last := by
  induction p with
  | nil => exact .nil
  | cons ids defn safe _ ih => exact .cons ids (defn.mono keep) safe ih

theorem SafeRipple.congruence (p : SafeRipple f conds a xs outA lastA)
    (q : SafeRipple f conds b ys outB lastB)
    (v : Valuation) (fixed : ∀ c ∈ conds, v c.1 = !c.2)
    (seed : GuardedWireEq f conds a b)
    (same : AlignedWires (fun (x y : Nat × Nat) =>
      GuardedWireEq f conds x.1 y.1 ∧ GuardedWireEq f conds x.2 y.2) xs ys) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (GuardedWireEq g conds) outA outB ∧ GuardedWireEq g conds lastA lastB ∧
      t.cost ≤ ((2*((3*(conds.length+3)+3)*16)+1)*11)*xs.length := by
  cases same with
  | nil =>
    cases p; cases q
    exact ⟨f,.nil,.nil,seed,by simp [Trace.cost]⟩
  | @cons x y tailX tailY agree rest =>
    obtain ⟨x0,x1⟩ := x
    obtain ⟨y0,y1⟩ := y
    cases p with
    | cons left hasL freshL tailL =>
      cases q with
      | cons right hasR freshR tailR =>
        have incid (j : Nat) (hj : j < 3) : GuardedWireEq f conds (left j) (right j) := by
          have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases h with rfl|rfl|rfl
          · exact agree.1
          · exact agree.2
          · exact seed
        obtain ⟨mid,t,after,tc⟩ := posAdder.existingCongruence left right conds hasL hasR
          (fun j a b c hc => ⟨freshL j a b c hc,freshR j a b c hc⟩) v fixed incid
        obtain ⟨g,u,all,last,uc⟩ := SafeRipple.congruence (tailL.mono t.keep) (tailR.mono t.keep)
          v fixed (after 13 (by decide)) (rest.mono (fun _ _ h => ⟨h.1.keep t,h.2.keep t⟩))
        refine ⟨g,t.thenDo u,.cons ((after 12 (by decide)).keep u) all,last,?_⟩
        rw [Trace.costThen]
        change t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*11 at tc
        rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ ((2*((3*(conds.length+3)+3)*16)+1)*11)]
        exact Nat.add_le_add tc uc
termination_by xs.length
decreasing_by simp_wf <;> simp_all

/-- A guard outside the adder's physical gate arena is allowed even
    when allocated after some operands or before a different adder. -/
def RangedRipple (f : Cnf) (lo hi seed : Nat) (xs : List (Nat × Nat))
    (out : List Nat) (carry : Nat) : Prop :=
  ∀ conds, (∀ d ∈ conds, d.1 < lo ∨ hi ≤ d.1) →
    SafeRipple f conds seed xs out carry

theorem RangedRipple.mono (r : RangedRipple f lo hi seed xs out carry)
    (keep : ∀ c ∈ f, c ∈ g) : RangedRipple g lo hi seed xs out carry :=
  fun conds external => (r conds external).mono keep

theorem RangedRipple.widen (r : RangedRipple f lo hi seed xs out carry)
    (low : lo' ≤ lo) (high : hi ≤ hi') :
    RangedRipple f lo' hi' seed xs out carry :=
  fun c h => r c fun d hd =>
    (h d hd).elim (fun p => .inl (Nat.lt_of_lt_of_le p low))
      (fun p => .inr (Nat.le_trans high p))

theorem SafeRipple.realized (p : SafeRipple f conds seed xs out carry) :
    RealizedRipple f seed xs out carry := by
  induction p with
  | nil => exact .nil
  | cons ids defn _ _ ih => exact .cons ids defn rfl rfl rfl ih

theorem RangedRipple.realized (p : RangedRipple f lo hi seed xs out carry) :
    RealizedRipple f seed xs out carry := (p [] (by simp)).realized

/-- The existing deterministic adder, with freshness justified by its
    allocation interval rather than an extra hypothesis per gate. -/
theorem buildWordRangedRipple (xs : List (Fin base × Fin base)) (carry : Fin base)
    (f : Cnf) :
    let p := buildWord xs carry
    RangedRipple (p.circuit.output f) base p.finish carry.val
      (xs.map fun x => (x.1.val,x.2.val)) (p.sum.map Fin.val) p.carry.val := by
  cases xs with
  | nil =>
    rw [buildWord]
    exact fun _ _ => .nil
  | cons x rest =>
    obtain ⟨a,b⟩ := x
    rw [buildWord]
    dsimp only
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have up : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := rest.map (fun x => (wordUp up x.1,wordUp up x.2))
    let p := buildWord ys (q.outputWires 13)
    let g := p.circuit.output (q.circuit.output f)
    have eq : (q.circuit.thenDo p.circuit).output f = g := q.circuit.outputThen _ _
    have grow : q.finish ≤ p.finish := by rw [p.size]; omega
    rw [eq]
    intro conds external
    have gate : posAdder.Realized g q.ids :=
      (posAdder.instantiateRealized w f).mono (p.circuit.keep _)
    have a0 : q.ids 0 = a.val := posAdder.instantiateOldOutput w 0 (by decide)
    have b1 : q.ids 1 = b.val := posAdder.instantiateOldOutput w 1 (by decide)
    have c2 : q.ids 2 = carry.val := posAdder.instantiateOldOutput w 2 (by decide)
    have safe (j : Nat) (h : 3 ≤ j) (k : j < 14) (d : Lit) (hd : d ∈ conds) :
        d.1 ≠ q.ids j := by
      have lower := posAdder.instantiateFreshOutput w ⟨j,k⟩ h
      have upper := (q.outputWires ⟨j,k⟩).isLt
      have e : q.ids j = (q.outputWires ⟨j,k⟩).val := by simp [Instance.ids,k]
      change base ≤ (q.outputWires ⟨j,k⟩).val at lower
      change (q.outputWires ⟨j,k⟩).val < q.finish at upper
      have out : d.1 < base ∨ p.finish ≤ d.1 := external d hd
      rw [e]
      rcases out with hlt|hge <;> omega
    have tr := buildWordRangedRipple ys (q.outputWires 13) (q.circuit.output f)
    have more : SafeRipple g conds (q.ids 13) (rest.map fun x => (x.1.val,x.2.val))
        (p.sum.map Fin.val) p.carry.val := by
      have wt : SafeRipple g conds (q.outputWires 13).val (ys.map fun x => (x.1.val,x.2.val))
        (p.sum.map Fin.val) p.carry.val := tr conds
          (fun d hd => (external d hd).elim (fun h => .inl (Nat.lt_of_lt_of_le h up)) Or.inr)
      simpa [ys,List.map_map,Function.comp_def,wordUp,Instance.ids] using wt
    have z := SafeRipple.cons q.ids gate safe more
    simpa [a0,b1,c2,Instance.ids,p,wordUp] using z
termination_by xs.length
decreasing_by simp_wf <;> simp_all [ys]

end HittingXor.ER
