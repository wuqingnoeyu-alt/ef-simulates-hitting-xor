import HittingXor.StateClauses
import HittingXor.CircuitWiring
import HittingXor.Words
import HittingXor.TraceArena
import HittingXor.TwinGates

namespace HittingXor.ER

set_option maxRecDepth 8192

/-- Two addition carries, three unsigned comparisons, and three equality flags.
    Inputs 8–10 are the next little-endian bits of the two operands and bound. -/
def boundedStep (s : Fin 8 -> Bool) (x y z : Bool) (i : Fin 8) : Bool :=
  let (sum,carry) := addBit x y (s 0)
  let (twice,nextCarry) := addBit z z (s 1)
  match i.val with
  | 0 => carry
  | 1 => nextCarry
  | 2 => Word.leColumn x z (s 2)
  | 3 => Word.leColumn y z (s 3)
  | 4 => Word.leColumn sum twice (s 4)
  | 5 => (!(sum != twice)) && s 5
  | 6 => (!(x != z)) && s 6
  | _ => (!(y != z)) && s 7

def boundedStateCode (s : Fin 8 -> Bool) : Nat :=
  (List.ofFn fun i : Fin 8 => if s i then 2 ^ i.val else 0).foldl (· + ·) 0

/-- The fixed point of the eight-bit transition from the normal zero/true seeds.
    Kernel checks below validate the list rather than trusting its generator. -/
def boundedState (s : Fin 8 -> Bool) : Bool :=
  [0,1,3,4,6,7,8,10,11,14,17,20,21,23,24,25,27,28,30,31,49,52,55,56,59,62,68,71,78,85,92,95,136,139,142,153,156,159,252,255].contains (boundedStateCode s)

def boundedSeed (i : Fin 8) : Bool := decide (2 ≤ i.val)

theorem boundedSeedAllowed : boundedState boundedSeed = true := by decide

private def transitionCheck (s : Fin 8 -> Bool) : Bool :=
  !boundedState s || (boolRows 3).all (fun t => boundedState (boundedStep s (t 0) (t 1) (t 2)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedTransitions : (boolRows 8).all transitionCheck = true := by decide

theorem boundedStateClosed (s : Fin 8 -> Bool) (h : boundedState s = true) (x y z : Bool) :
    boundedState (boundedStep s x y z) = true := by
  have check := List.all_eq_true.mp checkedTransitions s (boolRowsComplete s)
  have ok : (boolRows 3).all (fun t => boundedState (boundedStep s (t 0) (t 1) (t 2))) = true := by
    simpa [transitionCheck,h] using check
  let t : Fin 3 -> Bool := fun i => if i.val = 0 then x else if i.val = 1 then y else z
  exact List.all_eq_true.mp ok t (boolRowsComplete t)

/-- With no overflow of twice the bound, both capped inputs imply the
    sum comparison, and equality of sums implies equality on both inputs. -/
def boundedConsequences (s : Fin 8 -> Bool) : Bool :=
  s 1 || !s 2 || !s 3 || (s 4 && (!s 5 || (s 6 && s 7)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedConsequences :
    (boolRows 8).all (fun s => !boundedState s || boundedConsequences s) = true := by decide

theorem boundedStateConcludes (s : Fin 8 -> Bool) (h : boundedState s = true) :
    boundedConsequences s = true := by
  simpa [h] using List.all_eq_true.mp checkedConsequences s (boolRowsComplete s)

/-- Actual AND gates for the capped-addition transition, with positive outputs. -/
def boundedColumn : Circuit 11 64 :=
  .gate (8,true) (9,false) (by decide) (by decide) <|
  .gate (8,false) (9,true) (by decide) (by decide) <|
  .gate (11,false) (12,false) (by decide) (by decide) <|
  .gate (13,false) (0,false) (by decide) (by decide) <|
  .gate (13,true) (0,true) (by decide) (by decide) <|
  .gate (14,false) (15,false) (by decide) (by decide) <|
  .gate (8,true) (9,true) (by decide) (by decide) <|
  .gate (13,false) (0,true) (by decide) (by decide) <|
  .gate (17,false) (18,false) (by decide) (by decide) <|
  .gate (10,true) (10,false) (by decide) (by decide) <|
  .gate (10,false) (10,true) (by decide) (by decide) <|
  .gate (20,false) (21,false) (by decide) (by decide) <|
  .gate (22,false) (1,false) (by decide) (by decide) <|
  .gate (22,true) (1,true) (by decide) (by decide) <|
  .gate (23,false) (24,false) (by decide) (by decide) <|
  .gate (10,true) (10,true) (by decide) (by decide) <|
  .gate (22,false) (1,true) (by decide) (by decide) <|
  .gate (26,false) (27,false) (by decide) (by decide) <|
  .gate (8,false) (10,true) (by decide) (by decide) <|
  .gate (8,true) (10,false) (by decide) (by decide) <|
  .gate (8,false) (10,true) (by decide) (by decide) <|
  .gate (30,false) (31,false) (by decide) (by decide) <|
  .gate (32,true) (2,true) (by decide) (by decide) <|
  .gate (29,false) (33,false) (by decide) (by decide) <|
  .gate (9,false) (10,true) (by decide) (by decide) <|
  .gate (9,true) (10,false) (by decide) (by decide) <|
  .gate (9,false) (10,true) (by decide) (by decide) <|
  .gate (36,false) (37,false) (by decide) (by decide) <|
  .gate (38,true) (3,true) (by decide) (by decide) <|
  .gate (35,false) (39,false) (by decide) (by decide) <|
  .gate (16,true) (25,false) (by decide) (by decide) <|
  .gate (16,false) (25,true) (by decide) (by decide) <|
  .gate (16,true) (25,false) (by decide) (by decide) <|
  .gate (42,false) (43,false) (by decide) (by decide) <|
  .gate (44,true) (4,true) (by decide) (by decide) <|
  .gate (41,false) (45,false) (by decide) (by decide) <|
  .gate (16,false) (25,true) (by decide) (by decide) <|
  .gate (16,true) (25,false) (by decide) (by decide) <|
  .gate (47,false) (48,false) (by decide) (by decide) <|
  .gate (49,true) (5,true) (by decide) (by decide) <|
  .gate (8,true) (10,false) (by decide) (by decide) <|
  .gate (8,false) (10,true) (by decide) (by decide) <|
  .gate (51,false) (52,false) (by decide) (by decide) <|
  .gate (53,true) (6,true) (by decide) (by decide) <|
  .gate (9,true) (10,false) (by decide) (by decide) <|
  .gate (9,false) (10,true) (by decide) (by decide) <|
  .gate (55,false) (56,false) (by decide) (by decide) <|
  .gate (57,true) (7,true) (by decide) (by decide) <|
  .gate (19,false) (19,false) (by decide) (by decide) <|
  .gate (28,false) (28,false) (by decide) (by decide) <|
  .gate (34,false) (34,false) (by decide) (by decide) <|
  .gate (40,false) (40,false) (by decide) (by decide) <|
  .gate (46,false) (46,false) (by decide) (by decide) <|
  .stop

def boundedOutput (i : Fin 8) : Fin 64 :=
  ⟨match i.val with
   | 0 => 59
   | 1 => 60
   | 2 => 61
   | 3 => 62
   | 4 => 63
   | 5 => 50
   | 6 => 54
   | _ => 58, by
      split <;> decide⟩

private theorem boundedIndices (i : Fin 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by
    have := i.isLt
    omega
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))

set_option maxHeartbeats 1000000 in
theorem boundedColumnBit (v : Valuation) (i : Fin 8) :
    boundedColumn.evaluate v (boundedOutput i).val =
      boundedStep (fun j => v j.val) (v 8) (v 9) (v 10) i := by
  rcases boundedIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change boundedColumn.evaluate v 59 = ((addBit (v 8) (v 9) (v 0)).2)
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h0 : v 0 <;>
      simp [Word.leColumn,addBit,h8,h9,h0]
  · change boundedColumn.evaluate v 60 = ((addBit (v 10) (v 10) (v 1)).2)
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h10 : v 10 <;> cases h1 : v 1 <;>
      simp [Word.leColumn,addBit,h10,h1]
  · change boundedColumn.evaluate v 61 = (Word.leColumn (v 8) (v 10) (v 2))
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h10 : v 10 <;> cases h2 : v 2 <;>
      simp [Word.leColumn,addBit,h8,h10,h2]
  · change boundedColumn.evaluate v 62 = (Word.leColumn (v 9) (v 10) (v 3))
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h9 : v 9 <;> cases h10 : v 10 <;> cases h3 : v 3 <;>
      simp [Word.leColumn,addBit,h9,h10,h3]
  · change boundedColumn.evaluate v 63 = (Word.leColumn (addBit (v 8) (v 9) (v 0)).1 (addBit (v 10) (v 10) (v 1)).1 (v 4))
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h4 : v 4 <;>
      simp [Word.leColumn,addBit,h8,h9,h10,h0,h1,h4]
  · change boundedColumn.evaluate v 50 = ((!((addBit (v 8) (v 9) (v 0)).1 != (addBit (v 10) (v 10) (v 1)).1)) && v 5)
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h5 : v 5 <;>
      simp [Word.leColumn,addBit,h8,h9,h10,h0,h1,h5]
  · change boundedColumn.evaluate v 54 = ((!(v 8 != v 10)) && v 6)
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h10 : v 10 <;> cases h6 : v 6 <;>
      simp [Word.leColumn,addBit,h8,h10,h6]
  · change boundedColumn.evaluate v 58 = ((!(v 9 != v 10)) && v 7)
    simp [boundedColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h9 : v 9 <;> cases h10 : v 10 <;> cases h7 : v 7 <;>
      simp [Word.leColumn,addBit,h9,h10,h7]

set_option maxRecDepth 1024

/-- Just the eight synthetic state wires are included in the invariant;
    the three actual word bits are read afresh at each column. -/
def boundedWire (w : Wiring 11 base) (i : Fin 8) : Nat :=
  ((boundedColumn.instantiate w).outputWires (boundedOutput i)).val

theorem seedBoundedState (prior : Fin 8 -> Nat)
    (units : ∀ i, [(prior i,boundedSeed i)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      (∀ row, boundedState row = false -> forbidState prior row ∈ g) ∧ t.cost ≤ 256 :=
  seedStateFromUnits boundedState boundedSeed boundedSeedAllowed prior units

private theorem boundedOutputFresh (j : Fin 8) : 11 ≤ (boundedOutput j).val := by
  rcases boundedIndices j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem boundedOutputUnique (i j : Fin 8)
    (eq : (boundedOutput i).val = (boundedOutput j).val) : i = j := by
  rcases boundedIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases boundedIndices j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact Fin.ext (by revert eq; decide)

theorem boundedWireUnique (w : Wiring 11 base) (i j : Fin 8)
    (eq : boundedWire w i = boundedWire w j) : i = j := by
  change ((boundedColumn.instantiate w).outputWires (boundedOutput i)).val =
    ((boundedColumn.instantiate w).outputWires (boundedOutput j)).val at eq
  rw [boundedColumn.instantiateNewIndex w _ (boundedOutputFresh i),
    boundedColumn.instantiateNewIndex w _ (boundedOutputFresh j)] at eq
  apply boundedOutputUnique
  have := boundedOutputFresh i
  have := boundedOutputFresh j
  omega

theorem boundedColumnAdvance (w : Wiring 11 base)
    (earlier : ∀ row, boundedState row = false ->
      forbidState (fun i => (w ⟨i.val,by omega⟩).val) row ∈ f) :
    let q := boundedColumn.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      (∀ row, boundedState row = false -> forbidState (boundedWire w) row ∈ g) ∧
      t.cost ≤ 2^8 * ((7*(64-11)+3*8+12) * 2^11) := by
  dsimp only
  let q := boundedColumn.instantiate w
  let xs := List.ofFn (fun j => (w j).val)
  have mem (j : Fin 11) : (w j).val ∈ xs := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j.val,by simpa only [xs,List.length_ofFn] using j.isLt,by simp only [xs,List.getElem_ofFn]⟩
  have hxs (j : Nat) (hm : j ∈ xs) : j < base := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have h : i < 11 := by simpa only [xs,List.length_ofFn] using hi
    have eq : (w ⟨i,h⟩).val = j := by simpa only [xs,List.getElem_ofFn] using he
    rw [← eq]
    exact (w ⟨i,h⟩).isLt
  have tr : KnownTransfer w (fun _ => true) (fun j => xs.contains j) := by
    intro i _
    simpa using mem i
  obtain ⟨g,t,all,cost⟩ := q.circuit.stateColumn (f := f) xs hxs
    (fun i : Fin 8 => (w ⟨i.val,by omega⟩).val) (boundedWire w)
    (fun s => boundedState s = true) boundedState (fun i => mem _)
    (fun i => boundedColumn.instantiateAvailable w tr (boundedOutput i) (boundedColumn.availableAll (fun _ => true) (fun _ _ => rfl) _ (boundedOutput i).isLt))
    (fun i => boundedColumn.instantiateFreshOutput w (boundedOutput i) (boundedOutputFresh i))
    (by
      intro v hv
      let vals : Valuation := fun j => if h : j < 11 then v (w ⟨j,h⟩).val else false
      have ag : Agree w vals v := by intro j; simp [vals,j.isLt]
      have eq : (fun i => q.circuit.evaluate v (boundedWire w i)) =
          boundedStep (fun i => v (w ⟨i.val,by omega⟩).val) (v (w 8).val) (v (w 9).val) (v (w 10).val) := by
        funext i
        have bridge := boundedColumn.instantiateEvaluate w ag (boundedOutput i)
        change boundedColumn.evaluate vals (boundedOutput i).val =
          q.circuit.evaluate v (boundedWire w i) at bridge
        rw [← bridge,boundedColumnBit]
        have h : (fun j : Fin 8 => vals j.val) = fun j => v (w ⟨j.val,by omega⟩).val := by
          funext j
          simp [vals,show j.val < 11 by omega]
        rw [h]
        rfl
      rw [eq]
      exact boundedStateClosed _ hv _ _ _)
    (by
      intro row hr
      apply earlier
      cases h : boundedState row <;> simp_all)
  refine ⟨g,t,all,?_⟩
  have hsize := boundedColumn.instantiateSize w
  have gap : q.finish-base = 64-11 := by change q.finish+11 = base+64 at hsize; omega
  have len : xs.length = 11 := by simp only [xs,List.length_ofFn]
  rw [gap,len] at cost
  exact cost

/-- On the real doubled-bound lane, each outgoing carry equals the
    current bound bit, independently of the incoming carry. -/
theorem boundedCarryLink (w : Wiring 11 base) (bit : Bool) :
    let q := boundedColumn.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [((w 10).val,!bit),(boundedWire w 1,bit)] ∈ g ∧ t.cost ≤ 764 := by
  dsimp only
  let q := boundedColumn.instantiate w
  let known : Nat -> Bool := fun i => (i == (w 10).val) || [((w 1).val)].contains i
  let templateKnown : Nat -> Bool := fun i => (i == 10) || (i == 1)
  have transfer : KnownTransfer w templateKnown known := by
    intro i hi
    change ((i.val == 10) || (i.val == 1)) = true at hi
    rcases Bool.or_eq_true_iff.mp hi with h | h
    · have eq : i = 10 := Fin.ext (beq_iff_eq.mp h)
      subst i
      simp [known]
    · have eq : i = 1 := Fin.ext (beq_iff_eq.mp h)
      subst i
      simp [known]
  have avail : q.circuit.available known (boundedWire w 1) = true :=
    boundedColumn.instantiateAvailable w transfer (boundedOutput 1) (by decide)
  have fresh : base ≤ boundedWire w 1 :=
    boundedColumn.instantiateFreshOutput w (boundedOutput 1) (by decide)
  have row (v : Valuation) (hs : v (w 10).val = bit) :
      q.circuit.evaluate v (boundedWire w 1) = bit := by
    let vals : Valuation := fun j => if h : j < 11 then v (w ⟨j,h⟩).val else false
    have ag : Agree w vals v := by intro j; simp [vals,j.isLt]
    have ev := boundedColumn.instantiateEvaluate w ag (boundedOutput 1)
    change boundedColumn.evaluate vals (boundedOutput 1).val =
      q.circuit.evaluate v (boundedWire w 1) at ev
    rw [← ev,boundedColumnBit]
    change (addBit (v (w 10).val) (v (w 10).val) (v (w 1).val)).2 = bit
    rw [hs]
    cases bit <;> simp [addBit]
  obtain ⟨g,t,hm,sz⟩ := q.circuit.emitLocalPinned (f := f)
    (c := [((w 10).val,!bit),(boundedWire w 1,bit)]) (w := 0)
    [((w 1).val)] (by intro j hj; rw [List.mem_singleton.mp hj]; exact (w 1).isLt)
    (w 10) bit (List.mem_cons_self ..) (by
      intro v h
      refine Or.inl ⟨boundedWire w 1,fresh,avail,?_⟩
      rw [row v h]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hsize := boundedColumn.instantiateSize w
  have gap : q.finish-base = 53 := by change q.finish+11 = base+64 at hsize; omega
  rw [gap] at sz
  change t.cost + 2 ≤ 766 at sz
  exact ⟨g,t,hm,by omega⟩

/-- Identify all re-wired outputs and the pointwise state transition;
    this is shared by the basic and top-carry runs. -/
theorem boundedEvaluate (w : Wiring 11 base) (v : Valuation) :
    (fun i => (boundedColumn.instantiate w).circuit.evaluate v (boundedWire w i)) =
      boundedStep (fun i => v (w ⟨i.val,by omega⟩).val) (v (w 8).val) (v (w 9).val) (v (w 10).val) := by
  let vals : Valuation := fun j => if h : j < 11 then v (w ⟨j,h⟩).val else false
  have ag : Agree w vals v := by intro j; simp [vals,j.isLt]
  funext i
  have ev := boundedColumn.instantiateEvaluate w ag (boundedOutput i)
  change boundedColumn.evaluate vals (boundedOutput i).val =
    (boundedColumn.instantiate w).circuit.evaluate v (boundedWire w i) at ev
  rw [← ev,boundedColumnBit]
  have h : (fun j : Fin 8 => vals j.val) = fun j => v (w ⟨j.val,by omega⟩).val := by
    funext j
    simp [vals,show j.val < 11 by omega]
  rw [h]
  rfl

def lastCapBit (xs : List (Nat × Nat × Nat)) (before : Option Nat) : Option Nat :=
  (xs.map fun x => x.2.2).getLast?.or before

private theorem lastCapBit_cons (x : Nat × Nat × Nat) (xs : List (Nat × Nat × Nat)) (before : Option Nat) :
    lastCapBit (x::xs) before = lastCapBit xs (some x.2.2) := by
  simp only [lastCapBit,List.map_cons,List.getLast?_cons]
  cases (xs.map fun y => y.2.2).getLast? <;> rfl

/-- Physical columns of a bounded-addition ripple. Each output in its
    fresh interval is realized by existing circuit clauses. The state links
    include the real comparator flags, not just their evaluated meanings. -/
inductive BoundedRipple (f : Cnf) (lo hi : Nat) :
    (Fin 8 → Nat) → List (Nat × Nat × Nat) → (Fin 8 → Nat) → Prop
  | nil : BoundedRipple f lo hi state [] state
  | cons (ids : Nat → Nat) :
      boundedColumn.Realized f ids →
      (∀ j, 11 ≤ j → j < 64 → lo ≤ ids j ∧ ids j < hi) →
      BoundedRipple f lo hi (fun i => ids (boundedOutput i).val) rest out →
      BoundedRipple f lo hi (fun i => ids i.val) ((ids 8,ids 9,ids 10)::rest) out

theorem BoundedRipple.retain (p : BoundedRipple f lo hi start xs out)
    (keep : ∀ c ∈ f, c ∈ g) (lower : l ≤ lo) (upper : hi ≤ h) :
    BoundedRipple g l h start xs out := by
  induction p with
  | nil => exact .nil
  | cons ids gate range _ ih =>
    exact .cons ids (gate.mono keep) (fun j a b =>
      let hr := range j a b
      ⟨Nat.le_trans lower hr.1,Nat.lt_of_lt_of_le hr.2 upper⟩) ih

set_option maxHeartbeats 1200000 in
/-- Wire-level finite-state run over arbitrary length, starting from the
    caller's seed clauses. The original word bits may alias each other. -/
theorem boundedRun (xs : List (Nat × Nat × Nat))
    (inputs : ∀ p ∈ xs, p.1 < base ∧ p.2.1 < base ∧ p.2.2 < base)
    (prior : Fin 8 -> Fin base) (before : Option Nat)
    (prevCarry : ∀ h, before = some h -> [(h,true),((prior 1).val,false)] ∈ f)
    (initial : ∀ row, boundedState row = false -> forbidState (fun j => (prior j).val) row ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Fin 8 -> Fin finish,
      finish = base + 53*xs.length ∧
      ((∀ i j, (prior i).val = (prior j).val -> i = j) ∨ xs ≠ [] -> ∀ i j, (last i).val = (last j).val -> i = j) ∧
      (∀ v : Valuation, (fun j => p.evaluate v (last j).val) =
        xs.foldl (fun s bits => boundedStep s (v bits.1) (v bits.2.1) (v bits.2.2))
          (fun j => v (prior j).val)) ∧
      BoundedRipple (p.output []) base finish (fun i => (prior i).val) xs (fun i => (last i).val) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ row, boundedState row = false -> forbidState (fun j => (last j).val) row ∈ g) ∧
        (∀ h, lastCapBit xs before = some h -> [(h,true),((last 1).val,false)] ∈ g) ∧
        t.cost ≤ 213385980*xs.length := by
  induction xs generalizing base f before with
  | nil =>
    exact ⟨base,.stop,prior,by simp,(by simp),(by intro v; rfl),.nil,f,.nil,initial,by simpa [lastCapBit] using prevCarry,by simp [Trace.cost]⟩
  | cons x rest ih =>
    have ⟨h1,h2,h3⟩ := inputs x (List.mem_cons_self ..)
    let w : Wiring 11 base := fun j =>
      if h : j.val < 8 then prior ⟨j.val,h⟩
      else if j.val = 8 then ⟨x.1,h1⟩
      else if j.val = 9 then ⟨x.2.1,h2⟩ else ⟨x.2.2,h3⟩
    let q := boundedColumn.instantiate w
    let next : Fin 8 -> Fin q.finish := fun j => q.outputWires (boundedOutput j)
    have shape : q.finish = base + 53 := by
      have hs := boundedColumn.instantiateSize w
      change q.finish + 11 = base + 64 at hs
      omega
    have old : (fun j : Fin 8 => (w ⟨j.val,by omega⟩).val) = fun j => (prior j).val := by
      funext j
      simp [w,j.isLt]
    obtain ⟨middle,t,exclusions,quota⟩ := boundedColumnAdvance (f := f) w (by simpa only [old] using initial)
    obtain ⟨_,raw,whereLink,szRaw⟩ := boundedCarryLink (f := f) w false
    obtain ⟨withCarry,add,incAdd,szAdd⟩ := raw.rebase middle t.keep
    have link : [(x.2.2,true),((next 1).val,false)] ∈ withCarry :=
      incAdd _ whereLink
    have restOld (y : Nat × Nat × Nat) (hm : y ∈ rest) :=
      inputs y (List.mem_cons_of_mem _ hm)
    have restNew (y : Nat × Nat × Nat) (hm : y ∈ rest) :
        y.1 < q.finish ∧ y.2.1 < q.finish ∧ y.2.2 < q.finish := by
      obtain ⟨z1,z2,z3⟩ := restOld y hm
      exact ⟨by omega,by omega,by omega⟩
    obtain ⟨finish,p,last,sz,distinct,ev,frames,tail,u,remaining,exitLink,szU⟩ :=
      ih restNew next (some x.2.2)
        (fun h hh => by cases hh; exact link)
        (fun row bad => add.keep _ (exclusions row bad))
    let seq := q.circuit.thenDo p
    let gates := p.output (q.circuit.output f)
    have same : seq.output f = gates := q.circuit.outputThen p f
    obtain ⟨g1,t1,inc1,sz1⟩  := (t.thenDo add).rebase gates (p.keep _)
    have future : ∀ c, c ∈ p.output withCarry -> c ∈ g1 :=
      p.outputSub (q.circuit.output f) withCarry g1 t1.keep inc1
    obtain ⟨g2,t2,inc2,sz2⟩ := u.rebase g1 future
    refine ⟨finish,seq,last,?_,?_,?_,?_,g2,same.symm ▸ t1.thenDo t2,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · intro _ i j eq
      exact distinct (Or.inl (boundedWireUnique w)) i j eq
    · intro v
      let pre := q.circuit.evaluate v
      have hseq : seq.evaluate v = p.evaluate pre := q.circuit.evaluateThen p v
      rw [hseq,ev pre]
      have step : (fun i => pre (next i).val) =
          boundedStep (fun j => v (prior j).val) (v x.1) (v x.2.1) (v x.2.2) := by
        have e := boundedEvaluate w v
        change (fun i => pre (next i).val) =
          boundedStep (fun i => v ((fun j : Fin 8 => (w ⟨j.val,by omega⟩).val) i))
            (v (w 8).val) (v (w 9).val) (v (w 10).val) at e
        rw [old] at e
        exact e
      rw [step]
      simp only [List.foldl_cons]
      generalize boundedStep (fun j => v (prior j).val) (v x.1) (v x.2.1) (v x.2.2) = s
      have congr (ys : List (Nat × Nat × Nat)) (sub : ∀ y ∈ ys, y ∈ rest) (s : Fin 8 -> Bool) :
          ys.foldl (fun s y => boundedStep s (pre y.1) (pre y.2.1) (pre y.2.2)) s =
          ys.foldl (fun s y => boundedStep s (v y.1) (v y.2.1) (v y.2.2)) s := by
        induction ys generalizing s with
        | nil => rfl
        | cons y ys jy =>
          have ⟨l,m,r⟩ := restOld y (sub y (List.mem_cons_self ..))
          simp only [List.foldl_cons]
          have a : pre y.1 = v y.1 := q.circuit.evaluateBelow v l
          have b : pre y.2.1 = v y.2.1 := q.circuit.evaluateBelow v m
          have c : pre y.2.2 = v y.2.2 := q.circuit.evaluateBelow v r
          rw [a,b,c]
          exact jy (fun z hz => sub z (List.mem_cons_of_mem _ hz)) _
      exact congr rest (fun _ h => h) s
    · change BoundedRipple (seq.output []) base finish _ _ _
      rw [show seq.output [] = p.output (q.circuit.output []) from q.circuit.outputThen p []]
      have goes : q.finish ≤ finish := by omega
      have sub : ∀ c ∈ p.output [], c ∈ p.output (q.circuit.output []) :=
        p.outputSub (q.circuit.output []) [] (p.output (q.circuit.output [])) (fun _ h => h) (by simp)
      have left : ∀ j : Fin 8, q.ids j.val = (prior j).val := by
        intro j
        let j64 : Fin 64 := ⟨j.val,Nat.lt_trans j.isLt (by decide)⟩
        have below : j64.val < 11 := Nat.lt_trans j.isLt (by decide)
        unfold Instance.ids
        rw [dif_pos (show j.val < 64 from j64.isLt)]
        exact (boundedColumn.instantiateOldOutput w j64 below).trans (congrFun old j)
      have i8 : q.ids 8 = x.1 := boundedColumn.instantiateOldOutput w 8 (by decide)
      have i9 : q.ids 9 = x.2.1 := boundedColumn.instantiateOldOutput w 9 (by decide)
      have i10 : q.ids 10 = x.2.2 := boundedColumn.instantiateOldOutput w 10 (by decide)
      have rg (j : Nat) (l : 11 ≤ j) (u : j < 64) : base ≤ q.ids j ∧ q.ids j < finish := by
        have e : q.ids j = (q.outputWires ⟨j,u⟩).val := by simp [Instance.ids,u]
        rw [e]
        exact ⟨boundedColumn.instantiateFreshOutput w ⟨j,u⟩ l,
          Nat.lt_of_lt_of_le (q.outputWires ⟨j,u⟩).isLt goes⟩
      have edge : (fun i : Fin 8 => q.ids (boundedOutput i).val) =
          (fun i => (next i).val) := by
        funext i
        simp only [next,Instance.ids,dif_pos (boundedOutput i).isLt]
      have restFrames : BoundedRipple (p.output (q.circuit.output [])) base finish
        (fun i => q.ids (boundedOutput i).val) rest (fun i => (last i).val) := by
        rw [edge]
        exact frames.retain sub (by omega : base ≤ q.finish) (Nat.le_refl _)
      have actual := BoundedRipple.cons q.ids
        ((boundedColumn.instantiateRealized w []).mono (p.keep (q.circuit.output []))) rg restFrames
      rw [i8,i9,i10] at actual
      have start : (fun i : Fin 8 => q.ids i.val) = fun i => (prior i).val := funext left
      rwa [start] at actual
    · intro row bad
      exact inc2 _ (remaining row bad)
    · intro h hh
      rw [lastCapBit_cons] at hh
      exact inc2 _ (exitLink h hh)
    · have c : (t1.thenDo t2).cost = t.cost + add.cost + u.cost := by
        rw [Trace.costThen,sz1,sz2,Trace.costThen]
      have k : (same.symm ▸ t1.thenDo t2 : Trace (seq.output f) g2).cost = (t1.thenDo t2).cost := by
        generalize t1.thenDo t2 = trace
        generalize seq.output f = other at same ⊢
        subst other
        rfl
      rw [k,c]
      change t.cost ≤ 213385216 at quota
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

/-- Project a clause from the final invariant using only its eight state
    wires. Target indices denote actual outputs of the arithmetic circuit. -/
theorem boundedClause (wires : Fin 8 -> Nat) (injective : ∀ i j, wires i = wires j -> i = j)
    (earlier : ∀ row, boundedState row = false -> forbidState wires row ∈ f)
    (target : List (Fin 8 × Bool)) (row : Fin 8 -> Bool)
    (pins : ∀ l ∈ target, row l.1 = !l.2)
    (denied : ∀ s : Fin 8 -> Bool, (∀ l ∈ target, s l.1 = !l.2) -> boundedState s = false) :
    let c := target.map fun l => (wires l.1,l.2)
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 6910 :=
  by
    obtain ⟨g,t,hm,sz⟩ := projectStateClause boundedState wires injective earlier target row pins denied
    change t.cost + 2 ≤ 6912 at sz
    exact ⟨g,t,hm,by omega⟩

/-- Incoming capped operands imply a capped sum; an equal sum forces each
    operand to reach the bound. All three are actual clausal consequences. -/
theorem boundedLinks (wires : Fin 8 -> Nat) (inj : ∀ i j, wires i = wires j -> i = j)
    (earlier : ∀ row, boundedState row = false -> forbidState wires row ∈ f) :
    ∃ g, ∃ t : Trace f g,
      [(wires 1,true),(wires 2,false),(wires 3,false),(wires 4,true)] ∈ g ∧
      [(wires 1,true),(wires 2,false),(wires 3,false),(wires 5,false),(wires 6,true)] ∈ g ∧
      [(wires 1,true),(wires 2,false),(wires 3,false),(wires 5,false),(wires 7,true)] ∈ g ∧
      t.cost ≤ 20730 := by
  let common : List (Fin 8 × Bool) := [(1,true),(2,false),(3,false)]
  let result : Fin 3 -> List (Fin 8 × Bool) := fun j => common ++
    if j.val = 0 then [(4,true)] else [(5,false),(if j.val = 1 then 6 else 7,true)]
  let c (i : Fin 3) := (result i).map fun p => (wires p.1,p.2)
  have split (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have k : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
    rcases k with k | k | k
    · exact Or.inl (Fin.ext k)
    · exact Or.inr (Or.inl (Fin.ext k))
    · exact Or.inr (Or.inr (Fin.ext k))
  have entry (i : Fin 3) :
      ∃ g, ∃ t : Trace f g, c i ∈ g ∧ t.cost ≤ 6910 := by
    apply boundedClause wires inj earlier (result i) (fun j => decide (j.val = 2 ∨ j.val = 3 ∨ j.val = 5))
    · intro l h
      rcases split i with rfl | rfl | rfl <;>
        simp [result,common] at h <;>
        rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro s h
      have a := h (1,true) (by
        rcases split i with rfl | rfl | rfl <;> simp [result,common])
      have b := h (2,false) (by
        rcases split i with rfl | rfl | rfl <;> simp [result,common])
      have d := h (3,false) (by
        rcases split i with rfl | rfl | rfl <;> simp [result,common])
      cases e : boundedState s with
      | false => rfl
      | true =>
        have fact := boundedStateConcludes s e
        rcases split i with rfl | rfl | rfl
        · have h4 := h (4,true) (by simp [result,common])
          simp [boundedConsequences,a,b,d,h4] at fact
        · have h5 := h (5,false) (by simp [result,common])
          have h6 := h (6,true) (by simp [result,common])
          simp [boundedConsequences,a,b,d,h5,h6] at fact
        · have h5 := h (5,false) (by simp [result,common])
          have h7 := h (7,true) (by simp [result,common])
          simp [boundedConsequences,a,b,d,h5,h7] at fact
  let cs := [c 0,c 1,c 2]
  obtain ⟨g,t,all,sz⟩ := deriveBatch f cs 6910 (by
    intro e he
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact entry 0
    · exact entry 1
    · exact entry 2)
  have cost : t.cost ≤ 20730 := by
    simp only [cs,List.length_cons,List.length_nil] at sz
    omega
  refine ⟨g,t,?_,?_,?_,cost⟩
  · exact all (c 0) (List.mem_cons_self ..)
  · exact all (c 1) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact all (c 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- Capped addition on a nonempty little-endian word. Starts from the
    ordinary true/false units, then emits all three usable clauses and
    returns the exact state wires interpreted by the ripple computation. -/
theorem emitBoundedWords (xs : List (Nat × Nat × Nat)) (nonempty : xs ≠ [])
    (inputs : ∀ p ∈ xs, p.1 < base ∧ p.2.1 < base ∧ p.2.2 < base)
    (hf : Bounded base f) (hi lo : Fin base)
    (hhi : [(hi.val,true)] ∈ f) (hlo : [(lo.val,false)] ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Fin 8 -> Fin finish,
      finish = base + 53*xs.length ∧
      (∀ v : Valuation, v hi.val = true -> v lo.val = false ->
        (fun i => p.evaluate v (last i).val) =
          xs.foldl (fun s bits => boundedStep s (v bits.1) (v bits.2.1) (v bits.2.2)) boundedSeed) ∧
      ∃ g, ∃ out : Emission f g, Bounded finish g ∧
        BoundedRipple g base finish (fun i => (if boundedSeed i then hi else lo).val) xs
          (fun i => (last i).val) ∧
        [((last 1).val,true),((last 2).val,false),((last 3).val,false),((last 4).val,true)] ∈ g ∧
        [((last 1).val,true),((last 2).val,false),((last 3).val,false),((last 5).val,false),
          ((last 6).val,true)] ∈ g ∧
        [((last 1).val,true),((last 2).val,false),((last 3).val,false),((last 5).val,false),
          ((last 7).val,true)] ∈ g ∧
        (∀ h, lastCapBit xs none = some h -> [(h,true),((last 1).val,false)] ∈ g) ∧
        out.cost ≤ 20986 + 213386033*xs.length := by
  let prior : Fin 8 -> Fin base := fun i => if boundedSeed i then hi else lo
  have units (i : Fin 8) : [((prior i).val,boundedSeed i)] ∈ f := by
    cases e : boundedSeed i
    · simpa [prior,e] using hlo
    · simpa [prior,e] using hhi
  obtain ⟨stem,t,initial,sz0⟩ := seedBoundedState (fun i => (prior i).val) units
  obtain ⟨finish,p,last,shape,inj,ev,frames,g,u,pruned,exitLink,sz1⟩ :=
    boundedRun xs inputs prior none (by simp) initial
  obtain ⟨g2,z,h1,h2,h3,sz2⟩ :=
    boundedLinks (fun j => (last j).val) (inj (Or.inr nonempty)) pruned
  obtain ⟨g1,t1,inc1,c1⟩ := t.rebase (p.output f) (p.keep _)
  have next : ∀ c ∈ p.output stem, c ∈ g1 :=
    p.outputSub f stem g1 t1.keep inc1
  obtain ⟨g2',u1,inc2,c2⟩ := u.rebase g1 next
  obtain ⟨g3,z1,inc3,c3⟩ := z.rebase g2' inc2
  obtain ⟨safe,v,outBound,c4,inc4⟩ := (t1.thenDo (u1.thenDo z1)).keepArena (p.outputBound hf)
  have retain (cs : List (Fin 8 × Bool))
      (hm : cs.map (fun j => ((last j.1).val,j.2)) ∈ g2) :
      cs.map (fun j => ((last j.1).val,j.2)) ∈ safe := by
    apply inc4 _ (inc3 _ hm)
    intro lit hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    exact (last j.1).isLt
  let out := (p.emit hf).append (.batch v .nil)
  refine ⟨finish,p,last,shape,?_,safe,out,outBound,?_,?_,?_,?_,?_,?_⟩
  · intro v htrue hfalse
    have e : (fun i => v (prior i).val) = boundedSeed := by
      funext i
      cases h : boundedSeed i <;> simp [prior,h,htrue,hfalse]
    rw [ev,e]
  · apply frames.retain _ (Nat.le_refl _) (Nat.le_refl _)
    intro c hc
    have inc : c ∈ p.output f := p.outputSub f [] (p.output f) (fun _ h => h) (by simp) c hc
    exact inc4 _ (z1.keep _ (u1.keep _ (t1.keep _ inc))) (p.outputBound hf _ inc)
  · exact retain [(1,true),(2,false),(3,false),(4,true)] h1
  · exact retain [(1,true),(2,false),(3,false),(5,false),(6,true)] h2
  · exact retain [(1,true),(2,false),(3,false),(5,false),(7,true)] h3
  · intro h hh
    apply inc4 _ (inc3 _ (z.keep _ (exitLink h hh)))
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · have top : (xs.map fun x => x.2.2).getLast? = some h := by
        by_cases e : (xs.map fun x => x.2.2).getLast? = none
        · simp [lastCapBit,e] at hh
        · cases e' : (xs.map fun x => x.2.2).getLast? with
          | none => exact False.elim (e e')
          | some a => simpa [lastCapBit,e'] using hh
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_of_getLast?_eq_some top)
      have hb := (inputs x hx).2.2
      exact Nat.lt_of_lt_of_le (eq ▸ hb) (by omega)
    · exact (last 1).isLt
  · have cz := p.emitCost hf
    unfold out
    rw [Emission.costAppend]
    simp only [Emission.cost,Nat.add_zero,c4,Trace.costThen,c1,c2,c3]
    omega

end HittingXor.ER
