import HittingXor.StateClauses
import HittingXor.CircuitWiring
import HittingXor.Words

namespace HittingXor.ER

/-- One unsigned comparison column, read least-significant bit first.
    The final wire is positive, so it can directly feed the next column. -/
def compareColumn : Circuit 3 9 :=
  .gate (0,true) (1,false) (by decide) (by decide) <|
  .gate (0,false) (1,true) (by decide) (by decide) <|
  .gate (3,false) (4,false) (by decide) (by decide) <|
  .gate (5,true) (2,true) (by decide) (by decide) <|
  .gate (4,false) (6,false) (by decide) (by decide) <|
  .gate (7,false) (7,false) (by decide) (by decide) .stop

theorem compareColumnBit (v : Valuation) :
    compareColumn.evaluate v 8 = Word.leColumn (v 0) (v 1) (v 2) := by
  cases ha : v 0 <;> cases hb : v 1 <;> cases hc : v 2 <;>
    simp [compareColumn,Circuit.evaluate,evaluateAnd,signedValue,Word.leColumn,ha,hb,hc]

def compareOutput (w : Wiring 3 base) : Nat :=
  ((compareColumn.instantiate w).outputWires ⟨8,by decide⟩).val

/-- Derive a concrete negative state row after a rewired column. Old
    exclusion units can be taken directly from a preceding proof batch. -/
theorem compareColumnAdvance (w : Wiring 3 base) (P Q : Bool -> Prop)
    (step : forall v : Valuation, P (v (w 2).val) ->
      Q (Word.leColumn (v (w 0).val) (v (w 1).val) (v (w 2).val)))
    (earlier : forall z, ¬ P z -> [((w 2).val,!z)] ∈ f) (bad : Bool) (hb : ¬ Q bad) :
    ∃ g, ∃ t : Trace ((compareColumn.instantiate w).circuit.output f) g,
      [(compareOutput w,!bad)] ∈ g ∧ t.cost ≤ 454 := by
  let q := compareColumn.instantiate w
  let i : Fin 9 := ⟨8,by decide⟩
  let xs := [(w 0).val, (w 1).val, (w 2).val]
  have idx (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by have := j.isLt; omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hx (j : Nat) (hm : j ∈ xs) : j < base := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact (w _).isLt
  have transfer : KnownTransfer w (fun _ => true) (fun j => xs.contains j) := by
    intro j _
    rcases idx j with h | h | h <;> subst j <;> simp [xs]
  have av : q.circuit.available (fun j => xs.contains j) (compareOutput w) = true :=
    compareColumn.instantiateAvailable w transfer i (by decide)
  have hnew : base ≤ compareOutput w := compareColumn.instantiateFreshOutput w i (by decide)
  have eval (v : Valuation) : q.circuit.evaluate v (compareOutput w) =
      Word.leColumn (v (w 0).val) (v (w 1).val) (v (w 2).val) := by
    let vals : Valuation := fun j => if h : j < 3 then v (w ⟨j,h⟩).val else false
    have ag : Agree w vals v := by
      intro j
      simp [vals,j.isLt]
    have out := compareColumn.instantiateEvaluate w ag i
    change compareColumn.evaluate vals 8 = q.circuit.evaluate v (compareOutput w) at out
    rw [← out, compareColumnBit]
    rfl
  have hs := q.circuit.stateTransition (f := f) xs hx (fun (_ : Fin 1) => (w 2).val)
    (fun (_ : Fin 1) => compareOutput w) (fun row => P (row 0)) (fun row => Q (row 0))
    (fun _ => by simp [xs]) (fun _ => av) (fun _ => hnew)
    (fun v hv => by simpa only [eval v] using step v hv)
    (fun row hr => by simpa [forbidState] using earlier (row 0) hr)
    (fun _ => bad) hb
  obtain ⟨g,t,hm,sz⟩ := hs
  have eq := compareColumn.instantiateSize w
  have gap : q.finish-base = 6 := by change q.finish+3 = base+9 at eq; omega
  simp [xs,gap] at sz
  exact ⟨g,t,by simpa [forbidState] using hm,by omega⟩

/-- Test the guard-sensitive path: a column on equal input wires preserves
    the earlier true comparison. An initial false comparator is not allowed. -/
theorem compareEqualFromEarlier :
    let wiring : Wiring 3 2 := fun j => if j.val = 2 then 1 else 0
    ∃ g, ∃ t : Trace ((compareColumn.instantiate wiring).circuit.output [[(1,true)]]) g,
      [(compareOutput wiring,true)] ∈ g ∧ t.cost ≤ 454 := by
  dsimp only
  let wiring : Wiring 3 2 := fun j => if j.val = 2 then 1 else 0
  apply compareColumnAdvance (f := [[(1,true)]]) wiring (· = true) (· = true) (bad := false)
  · intro v h
    change v 1 = true at h
    change Word.leColumn (v 0) (v 0) (v 1) = true
    cases e : v 0 <;> simp [Word.leColumn,h]
  · intro z h
    cases z <;> simp_all [wiring]
  · decide

/-- An arbitrary-width concrete run: reflexivity of unsigned comparison.
    Each output unit is reused as the next column's prior-state clause.
    The input supplies the usual true initial state, not later units. -/
theorem compareReflexiveRun (xs : List Nat) (within : forall j, j ∈ xs -> j < base)
    (seed : Fin base) (initial : [(seed.val,true)] ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ result : Fin finish,
      finish = base + 6*xs.length ∧
      ∃ g, ∃ t : Trace (p.output f) g, [(result.val,true)] ∈ g ∧ t.cost ≤ 454*xs.length := by
  induction xs generalizing base f with
  | nil => exact ⟨base,.stop,seed,by simp,f,.nil,initial,by simp [Trace.cost]⟩
  | cons bit rest ih =>
    let x : Fin base := ⟨bit,within _ (List.mem_cons_self ..)⟩
    let wires : Wiring 3 base := fun j => if j.val = 2 then seed else x
    let col := compareColumn.instantiate wires
    let out := col.outputWires ⟨8,by decide⟩
    have hstep (v : Valuation) (hs : v (wires 2).val = true) :
        Word.leColumn (v (wires 0).val) (v (wires 1).val) (v (wires 2).val) = true := by
      change v seed.val = true at hs
      change Word.leColumn (v x.val) (v x.val) (v seed.val) = true
      cases he : v x.val <;> simp [Word.leColumn,hs]
    have old (z : Bool) (hz : ¬ z = true) : [((wires 2).val,!z)] ∈ f := by
      cases z
      · exact initial
      · exact (hz rfl).elim
    obtain ⟨early,t,mid,hcost⟩ := compareColumnAdvance wires (· = true) (· = true)
      hstep old false (by decide)
    have colSize : col.finish = base+6 := by
      have eq := compareColumn.instantiateSize wires
      change col.finish+3 = base+9 at eq
      omega
    have boundRest (j : Nat) (hm : j ∈ rest) : j < col.finish := by
      have h0 := within j (List.mem_cons_of_mem _ hm)
      omega
    obtain ⟨finish,p,last,hs,tail,u,goal,hsz⟩ := ih boundRest out mid
    let gates := p.output (col.circuit.output f)
    obtain ⟨g1,t1,inc1,cost1⟩ := t.rebase gates (p.keep _)
    have avail1 : forall c, c ∈ gates -> c ∈ g1 := t1.keep
    have future : forall c, c ∈ p.output early -> c ∈ g1 :=
      p.outputSub (col.circuit.output f) early g1 avail1 inc1
    obtain ⟨g2,t2,inc2,cost2⟩ := u.rebase g1 future
    let seq := col.circuit.thenDo p
    have heq : seq.output f = gates := col.circuit.outputThen p f
    refine ⟨finish,seq,last,?_,g2,heq.symm ▸ t1.thenDo t2,inc2 _ goal,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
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
      omega


end HittingXor.ER
