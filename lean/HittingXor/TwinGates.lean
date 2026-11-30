import HittingXor.GuardedCongruence
import HittingXor.CircuitWiring
import HittingXor.TraceArena

namespace HittingXor.ER

private def addLeft (w : Wiring n base) : Wiring (n+1) (base+2) :=
  fun i => (w.next i).castSucc

private def addRight (w : Wiring n base) : Wiring (n+1) (base+2) :=
  Wiring.next (base := base+1) (fun i : Fin n => (w i).castSucc)

private def twinFront (l r : Wiring n base) (a b : Lit) (ha : a.1 < n) (hb : b.1 < n) :
    Circuit base (base+2) :=
  .gate (l.lit a ha) (l.lit b hb) (l ⟨a.1,ha⟩).isLt (l ⟨b.1,hb⟩).isLt <|
    .gate (r.lit a ha) (r.lit b hb)
      (by have := (r ⟨a.1,ha⟩).isLt; simpa [Wiring.lit] using Nat.lt.step this)
      (by have := (r ⟨b.1,hb⟩).isLt; simpa [Wiring.lit] using Nat.lt.step this)
      .stop

structure Twin (k base : Nat) where
  finish : Nat
  circuit : Circuit base finish
  left : Wiring k finish
  right : Wiring k finish

/-- Instantiate the same typed gate template on two sets of wires. Gate
    pairs are fresh and interleaved; the original inputs may be shared. -/
def Circuit.twin (p : Circuit n k) (l r : Wiring n base) : Twin k base :=
  match p with
  | .stop => ⟨base,.stop,l,r⟩
  | .gate a b ha hb rest =>
    let q := rest.twin (addLeft l) (addRight r)
    ⟨q.finish,(twinFront l r a b ha hb).thenDo q.circuit,q.left,q.right⟩

theorem Circuit.twinSize (p : Circuit n k) (l r : Wiring n base) :
    (p.twin l r).finish + 2*n = base+2*k := by
  induction p generalizing base with
  | stop => rfl
  | @gate n k a b ha hb rest ih =>
    have size := ih (addLeft l) (addRight r)
    simp only [twin]
    omega

private theorem twinFrontAgree (l r : Wiring n base)
    (a b : Lit) (ha : a.1 < n) (hb : b.1 < n) (v u z : Valuation)
    (hl : Agree l u v) (hr : Agree r z v) :
    Agree (addLeft l) (evaluateAnd u n a b) ((twinFront l r a b ha hb).evaluate v) ∧
    Agree (addRight r) (evaluateAnd z n a b) ((twinFront l r a b ha hb).evaluate v) := by
  have oldL (i : Fin n) : (l i).val < base := (l i).isLt
  have oldR (i : Fin n) : (r i).val < base := (r i).isLt
  let v' := (twinFront l r a b ha hb).evaluate v
  have keep (j : Nat) (hj : j < base) : v' j = v j :=
    (twinFront l r a b ha hb).evaluateBelow v hj
  have rowL : v' base = (signedValue v (l.lit a ha) && signedValue v (l.lit b hb)) := by
    show (if base = base+1 then _ else evaluateAnd v base (l.lit a ha) (l.lit b hb) base) = _
    simp [evaluateAnd]
  have rowR : v' (base+1) = (signedValue v (r.lit a ha) && signedValue v (r.lit b hb)) := by
    change evaluateAnd (evaluateAnd v base (l.lit a ha) (l.lit b hb)) (base+1)
      (r.lit a ha) (r.lit b hb) (base+1) = _
    have xa : (r ⟨a.1,ha⟩).val ≠ base := Nat.ne_of_lt (oldR _)
    have xb : (r ⟨b.1,hb⟩).val ≠ base := Nat.ne_of_lt (oldR _)
    simp [evaluateAnd,signedValue,Wiring.lit,xa,xb]
  constructor
  · intro i
    by_cases h : i.val < n
    · have neq := Nat.ne_of_lt h
      change evaluateAnd u n a b i.val = v' (addLeft l i).val
      rw [show (addLeft l i).val = (l ⟨i.val,h⟩).val by simp [addLeft,Wiring.next,h],keep _ (oldL _)]
      simpa [evaluateAnd,neq] using hl ⟨i.val,h⟩
    · have eq : i.val = n := by have := i.isLt; omega
      have wi : (addLeft l i).val = base := by simp [addLeft,Wiring.next,h]
      change evaluateAnd u n a b i.val = v' (addLeft l i).val
      rw [eq,wi,rowL]
      have e1 := hl ⟨a.1,ha⟩
      have e2 := hl ⟨b.1,hb⟩
      simp [evaluateAnd,signedValue,Wiring.lit,e1,e2]
  · intro i
    by_cases h : i.val < n
    · have neq := Nat.ne_of_lt h
      change evaluateAnd z n a b i.val = v' (addRight r i).val
      rw [show (addRight r i).val = (r ⟨i.val,h⟩).val by simp [addRight,Wiring.next,h],keep _ (oldR _)]
      simpa [evaluateAnd,neq] using hr ⟨i.val,h⟩
    · have eq : i.val = n := by have := i.isLt; omega
      have wi : (addRight r i).val = base+1 := by simp [addRight,Wiring.next,h]
      change evaluateAnd z n a b i.val = v' (addRight r i).val
      rw [eq,wi,rowR]
      have e1 := hr ⟨a.1,ha⟩
      have e2 := hr ⟨b.1,hb⟩
      simp [evaluateAnd,signedValue,Wiring.lit,e1,e2]

theorem Circuit.twinEvaluate (p : Circuit n k) (l r : Wiring n base)
    (hl : Agree l u v) (hr : Agree r z v) :
    let q := p.twin l r
    Agree q.left (p.evaluate u) (q.circuit.evaluate v) ∧
      Agree q.right (p.evaluate z) (q.circuit.evaluate v) := by
  induction p generalizing base u z v with
  | stop => exact ⟨hl,hr⟩
  | @gate n k a b ha hb rest ih =>
    let front := twinFront l r a b ha hb
    let next := rest.twin (addLeft l) (addRight r)
    have h := twinFrontAgree l r a b ha hb v u z hl hr
    obtain ⟨left,right⟩ := ih (addLeft l) (addRight r) h.1 h.2
    change Agree next.left (rest.evaluate (evaluateAnd u n a b)) ((front.thenDo next.circuit).evaluate v) ∧
      Agree next.right (rest.evaluate (evaluateAnd z n a b)) ((front.thenDo next.circuit).evaluate v)
    rw [front.evaluateThen]
    exact ⟨left,right⟩

private theorem arenaLe (p : Circuit n k) : n ≤ k := by
  induction p with
  | stop => exact Nat.le_refl _
  | gate _ _ _ _ _ ih => omega

/-- Numeric gate positions exposed by an instantiated template. -/
def Instance.ids (q : Instance k base) (i : Nat) : Nat :=
  if h : i < k then (q.outputWires ⟨i,h⟩).val else 0

/-- The exact mapped axioms are present in the allocated circuit.
    Proofs may use this witness later without constructing another copy. -/
theorem Circuit.instantiateRealized (p : Circuit n k) (w : Wiring n base) (f : Cnf) :
    let q := p.instantiate w
    p.Realized (q.circuit.output f) q.ids := by
  dsimp only
  induction p generalizing base f with
  | stop => exact True.intro
  | @gate n k a b ha hb rest ih =>
    let q := rest.instantiate w.next
    let axioms := ext base (w.lit a ha) (w.lit b hb)
    change (∀ c ∈ ext (q.ids n) (q.ids a.1,a.2) (q.ids b.1,b.2),
      c ∈ q.circuit.output (axioms ++ f)) ∧ rest.Realized (q.circuit.output (axioms ++ f)) q.ids
    have enough : n+1 ≤ k := arenaLe rest
    have pos (i : Nat) (hi : i < n+1) :
        q.ids i = (w.next ⟨i,hi⟩).val := by
      have hk : i < k := by omega
      have e := rest.instantiateOldOutput w.next (⟨i,hk⟩ : Fin k) hi
      simpa only [q,Instance.ids,dif_pos hk] using e
    have pn : q.ids n = base := by
      have he := pos n (by omega)
      simpa [Wiring.next] using he
    have pa : (q.ids a.1,a.2) = w.lit a ha := by
      have he := pos a.1 (by omega)
      simp only [Wiring.lit,he,Wiring.next,dif_pos ha] <;> rfl
    have pb : (q.ids b.1,b.2) = w.lit b hb := by
      have he := pos b.1 (by omega)
      simp only [Wiring.lit,he,Wiring.next,dif_pos hb] <;> rfl
    refine ⟨?_,ih w.next (axioms ++ f)⟩
    intro c hc
    rw [pn,pa,pb] at hc
    exact q.circuit.keep _ _ (List.mem_append.mpr (Or.inl hc))

/-- Emit conditional equality for every concrete twin wire. Each step
    consumes only already-emitted clauses and gate axioms; the bound is
    linear in gates for a fixed guard width. -/
theorem Circuit.twinCongruence (p : Circuit n k) (l r : Wiring n base) (conds : Clause)
    (before : ∀ c ∈ conds, c.1 < base)
    (v : Valuation) (hguard : ∀ c ∈ conds, v c.1 = !c.2)
    (inputs : ∀ i, GuardedWireEq f conds (l i).val (r i).val) :
    let q := p.twin l r
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      (∀ i, GuardedWireEq g conds (q.left i).val (q.right i).val) ∧
        t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*(k-n) := by
  dsimp only
  induction p generalizing base f with
  | stop =>
    exact ⟨f,.nil,inputs,by simp [Trace.cost]⟩
  | @gate n k a b ha hb rest ih =>
    let front := twinFront l r a b ha hb
    let left := l.lit a ha
    let right := l.lit b hb
    let left' := r.lit a ha
    let right' := r.lit b hb
    have col (c : Clause) (hm : c ∈ ext base left right) : c ∈ front.output f := by
      change c ∈ ext (base+1) left' right' ++ (ext base left right ++ f)
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))
    have cor (c : Clause) (hm : c ∈ ext (base+1) left' right') : c ∈ front.output f := by
      change c ∈ ext (base+1) left' right' ++ (ext base left right ++ f)
      exact List.mem_append.mpr (Or.inl hm)
    have liftInputs (i : Fin n) : GuardedWireEq (front.output f) conds (l i).val (r i).val :=
      (inputs i).imp_right (fun h b => front.keep _ _ (h b))
    obtain ⟨middle,t,new,price⟩ := guardedAndCongruence (f := front.output f) conds base (base+1)
      left right left' right' rfl rfl (liftInputs ⟨a.1,ha⟩) (liftInputs ⟨b.1,hb⟩) col cor (by omega)
      (fun c hc => by have h := before c hc; exact ⟨by omega,by omega⟩) v hguard
    have prepared (i : Fin (n+1)) : GuardedWireEq middle conds
        (addLeft l i).val (addRight r i).val := by
      by_cases hi : i.val < n
      · have h := (liftInputs ⟨i.val,hi⟩).keep t
        simpa [addLeft,addRight,Wiring.next,hi] using h
      · simpa [addLeft,addRight,Wiring.next,hi] using new
    let q := rest.twin (addLeft l) (addRight r)
    obtain ⟨tail,u,final,szU⟩ := ih (f := middle) (addLeft l) (addRight r)
      (fun c hc => Nat.lt_trans (before c hc) (by omega)) prepared
    let gates := q.circuit.output (front.output f)
    obtain ⟨g1,a,inc1,c1⟩ := t.rebase gates (q.circuit.keep _)
    have inc : ∀ c, c ∈ q.circuit.output middle -> c ∈ g1 :=
      q.circuit.outputSub (front.output f) middle g1 a.keep inc1
    obtain ⟨g2,b,inc2,c2⟩ := u.rebase g1 inc
    have shape : (front.thenDo q.circuit).output f = gates := front.outputThen q.circuit f
    change ∃ g, ∃ t : Trace ((front.thenDo q.circuit).output f) g,
      (∀ i, GuardedWireEq g conds (q.left i).val (q.right i).val) ∧
        t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*(k-n)
    refine ⟨g2,shape.symm ▸ a.thenDo b,(fun i => (final i).imp_right (fun d s => inc2 _ (d s))),?_⟩
    have cast : (shape.symm ▸ a.thenDo b : Trace ((front.thenDo q.circuit).output f) g2).cost =
        (a.thenDo b).cost := by
      generalize a.thenDo b = trace
      generalize (front.thenDo q.circuit).output f = other at shape ⊢
      subst other
      rfl
    rw [cast,Trace.costThen,c1,c2]
    have steps : k-n = (k-(n+1))+1 := by
      have mono : n+1 ≤ k := arenaLe rest
      omega
    rw [steps,Nat.mul_add,Nat.mul_one]
    omega

/-- Lift a selected raw input to the fixed bit under a single guard.
    The otherwise-tautological direction is derived from a fresh copy
    gate, rather than assumed as a premise or claimed from an empty CNF. -/
theorem emitGuardedConstantInput (z constant : Fin base) (bit : Bool)
    (hf : Bounded base f) (known : [(constant.val,bit)] ∈ f) :
    ∃ g, ∃ out : Emission f g,
      Bounded (base+1) g ∧ GuardedWireEq g [(z.val,!bit)] z.val constant.val ∧ out.cost ≤ 4 := by
  let l : Lit := (z.val,true)
  let q : Circuit base (base+1) := .gate l l z.isLt z.isLt .stop
  let form := q.output f
  have c₁ : (base,true) :: [(z.val,false),(z.val,false)] ∈ form := by
    change [(base,true),flip l,flip l] ∈ ext base l l ++ f
    simp [ext]
  have c₂ : (base,false) :: [(z.val,true)] ∈ form := by
    change [(base,false),l] ∈ ext base l l ++ f
    simp [ext]
  let tautoClause : Clause := [(z.val,false),(z.val,false),(z.val,true)]
  let ctx := tautoClause :: form
  let forward : Trace form ctx := .res (s := true) c₁ c₂ .nil
  have retained : [(constant.val,bit)] ∈ ctx :=
    forward.keep _ (q.keep _ _ known)
  let target (b : Bool) : Clause := [(z.val,!bit),(z.val,!b),(constant.val,b)]
  have reorder₁ : ∀ l ∈ ([(constant.val,bit)] : Clause), l ∈ target bit := by
    simp [target]
  let first : Trace ctx (target bit :: ctx) := .weak retained reorder₁ .nil
  have reorder₂ : ∀ l ∈ tautoClause, l ∈ target (!bit) := by
    cases bit <;> simp [tautoClause,target]
  let second : Trace (target bit :: ctx) (target (!bit) :: target bit :: ctx) :=
    .weak (List.mem_cons_of_mem _ (List.mem_cons_self ..)) reorder₂ .nil
  let out := (q.emit hf).append (.batch (forward.thenDo (first.thenDo second)) .nil)
  refine ⟨_,out,?_,Or.inr ?_,?_⟩
  · intro c hc
    change c ∈ target (!bit) :: target bit :: tautoClause :: form at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · intro a ha
      simp only [target,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact (Nat.lt.step z.isLt)
      · exact (Nat.lt.step z.isLt)
      · exact (Nat.lt.step constant.isLt)
    · intro a ha
      simp only [target,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact (Nat.lt.step z.isLt)
      · exact (Nat.lt.step z.isLt)
      · exact (Nat.lt.step constant.isLt)
    · intro a ha
      simp only [tautoClause,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact (Nat.lt.step z.isLt)
    · exact q.outputBound hf c hc
  · intro b
    by_cases h : b = bit
    · subst b
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · have e : b = !bit := by cases b <;> cases bit <;> simp_all
      subst b
      exact List.mem_cons_self ..
  · show out.cost ≤ 4
    exact Nat.le_refl 4

/-- Transport an available equality/comparator truth into the selected
    branch on the exact copied output wire. -/
theorem emitSelectedTrue (z old copy : Nat) (branch : Bool)
    (eq : GuardedWireEq f [(z,!branch)] old copy)
    (value : [(old,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(z,!branch),(copy,true)] ∈ g ∧ t.cost ≤ 2 := by
  cases eq with
  | inl same =>
    subst copy
    let t : Trace f ([(z,!branch),(old,true)] :: f) := .weak value (by simp) .nil
    exact ⟨_,t,List.mem_cons_self ..,by change 1 ≤ 2; decide⟩
  | inr eq =>
    let new : Clause := [(z,!branch),(copy,true)]
    let temp : Clause := (old,false) :: new
    have perm : ∀ l ∈ ([(z,!branch),(old,false),(copy,true)] : Clause), l ∈ temp := by
      intro l h
      simp only [temp,new,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    let t : Trace f (new :: temp :: f) :=
      .weak (eq true) perm (.res (s := false) (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ value) .nil)
    exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩

/-- Once the same output holds under either truth value of the selected
    input bit, resolve on that bit and remove the one duplicate. -/
theorem emitSelectedUnit (z out : Nat)
    (lo : [(z,true),(out,true)] ∈ f) (hi : [(z,false),(out,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(out,true)] ∈ g ∧ t.cost ≤ 2 := by
  let t : Trace f ([(out,true)] :: [(out,true),(out,true)] :: f) :=
    .res (s := true) lo hi (.weak (List.mem_cons_self ..) (by simp [resolvent]) .nil)
  exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩

/-- Assemble the two actual gate networks and their conditional clauses. -/
theorem emitTwinCongruence (p : Circuit n k) (l r : Wiring n base) (conds : Clause)
    (hf : Bounded base f) (before : ∀ c ∈ conds, c.1 < base)
    (v : Valuation) (fixed : ∀ c ∈ conds, v c.1 = !c.2)
    (inputs : ∀ i, GuardedWireEq f conds (l i).val (r i).val) :
    let q := p.twin l r
    ∃ g, ∃ out : Emission f g, Bounded q.finish g ∧
      (∀ i, GuardedWireEq g conds (q.left i).val (q.right i).val) ∧
        out.cost ≤ (2*((3*(conds.length+3)+3)*16)+3)*(k-n) := by
  dsimp only
  let q := p.twin l r
  obtain ⟨g,t,outputs,sz⟩ := p.twinCongruence l r conds before v fixed inputs
  obtain ⟨safe,u,fit,cost,retain⟩ := t.keepArena (q.circuit.outputBound hf)
  let out := (q.circuit.emit hf).append (.batch u .nil)
  have gates := q.circuit.emitCost hf
  have size := p.twinSize l r
  have h : n ≤ k := arenaLe p
  have hd : (q.circuit.emit hf).cost = 2*(k-n) := by
    change q.finish + 2*n = base + 2*k at size
    omega
  have qge : base ≤ q.finish := arenaLe q.circuit
  refine ⟨safe,out,fit,?_,?_⟩
  · intro i
    apply (outputs i).imp_right
    intro eq bit
    apply retain _ (eq bit)
    intro l hl
    rcases List.mem_append.mp hl with hc | hx
    · exact Nat.lt_of_lt_of_le (before l hc) qge
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact (q.left i).isLt
      · exact (q.right i).isLt
  unfold out
  rw [Emission.costAppend,hd]
  simp only [Emission.cost,Nat.add_zero,cost]
  rw [show 2*((3*(conds.length+3)+3)*16)+3 = 2+ (2*((3*(conds.length+3)+3)*16)+1) by omega, Nat.add_mul]
  omega

/-- Concrete regression: select the false branch of a raw input and
    carry it through an AND with an inverted shared second input.
    The output clauses use the actual, distinct allocated IDs 4 and 5. -/
theorem selectedGateRegression :
    let f : Cnf := [[(1,false)]]
    ∃ g, ∃ out : Emission f g,
      [(0,true),(4,false),(5,true)] ∈ g ∧ [(0,true),(4,true),(5,false)] ∈ g ∧
        out.cost ≤ 487 := by
  dsimp only
  have hF : Bounded 3 [[(1,false)]] := by
    intro c hc l hl
    rw [List.mem_singleton.mp hc] at hl
    rw [List.mem_singleton.mp hl]
    decide
  obtain ⟨stem,seed,fit,known,hseed⟩ := emitGuardedConstantInput (base := 3)
    (0 : Fin 3) (1 : Fin 3) false hF (List.mem_cons_self ..)
  let p : Circuit 2 3 := .gate (0,true) (1,false) (by decide) (by decide) .stop
  let l : Wiring 2 4 := fun i => if i.val = 0 then 0 else 2
  let r : Wiring 2 4 := fun i => if i.val = 0 then 1 else 2
  have input (i : Fin 2) : GuardedWireEq stem [(0,true)] (l i).val (r i).val := by
    by_cases h : i.val = 0
    · simpa [l,r,h] using known
    · simp [l,r,h,GuardedWireEq]
  obtain ⟨g,t,safe,both,price⟩ := emitTwinCongruence p l r [(0,true)] fit
    (by intro c hc; rw [List.mem_singleton.mp hc]; decide)
    (fun _ => false) (by intro c hc; rw [List.mem_singleton.mp hc]; rfl) input
  have eq : GuardedWireEq g [(0,true)] 4 5 := both 2
  rcases eq with eq | ok
  · have : (4 : Nat) ≠ 5 := by decide
    exact False.elim (this eq)
  · refine ⟨g,seed.append t,ok true,ok false,?_⟩
    rw [Emission.costAppend]
    change t.cost ≤ 483 at price
    omega

end HittingXor.ER
