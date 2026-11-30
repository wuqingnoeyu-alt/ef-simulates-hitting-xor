import HittingXor.StateClauses
import HittingXor.CircuitWiring
import HittingXor.Words
import HittingXor.TraceArena
import HittingXor.TwinGates

namespace HittingXor.ER

private theorem digitInjective {a b : Bool} (h : digit a = digit b) : a = b := by
  cases a <;> cases b <;> simp_all [digit]

/-- A regrouping column needs just the equality of the three total carries
    on each side. This invariant avoids trusting a reachable-state table
    for the six-adder machine, including at its initial zero state. -/
theorem regroupCarries (a b c d e f x y z w : Bool)
    (balance : digit a + digit b + digit c = digit d + digit e + digit f) :
    let xy := addBit x y a
    let zw := addBit z w b
    let l := addBit xy.1 zw.1 c
    let xz := addBit x z d
    let yw := addBit y w e
    let r := addBit xz.1 yw.1 f
    l.1 = r.1 ∧ digit xy.2 + digit zw.2 + digit l.2 = digit xz.2 + digit yw.2 + digit r.2 := by
  dsimp only
  have hxy := columnCorrect x y a
  have hzw := columnCorrect z w b
  have hxz := columnCorrect x z d
  have hyw := columnCorrect y w e
  have hl := columnCorrect (addBit x y a).1 (addBit z w b).1 c
  have hr := columnCorrect (addBit x z d).1 (addBit y w e).1 f
  have bl := Word.digitBound (addBit (addBit x y a).1 (addBit z w b).1 c).1
  have br := Word.digitBound (addBit (addBit x z d).1 (addBit y w e).1 f).1
  constructor
  · apply digitInjective
    omega
  · omega


/-- Six carry bits and the two new word bits, without a prefix-match wire.
    The last two bits are outputs, not inputs to the next arithmetic step. -/
def regroupStep (s : Fin 8 → Bool) (u : Fin 4 → Bool) (i : Fin 8) : Bool :=
  let xy := addBit (u 0) (u 1) (s 0)
  let zw := addBit (u 2) (u 3) (s 1)
  let l := addBit xy.1 zw.1 (s 2)
  let xz := addBit (u 0) (u 2) (s 3)
  let yw := addBit (u 1) (u 3) (s 4)
  let r := addBit xz.1 yw.1 (s 5)
  match i.val with
  | 0 => xy.2
  | 1 => zw.2
  | 2 => l.2
  | 3 => xz.2
  | 4 => yw.2
  | 5 => r.2
  | 6 => l.1
  | _ => r.1

def regroupState (s : Fin 8 → Bool) : Bool :=
  decide (digit (s 0) + digit (s 1) + digit (s 2) = digit (s 3) + digit (s 4) + digit (s 5)) &&
    (s 6 == s 7)

theorem regroupStateClosed (s : Fin 8 → Bool) (u : Fin 4 → Bool) (h : regroupState s = true) :
    regroupState (regroupStep s u) = true := by
  have balance := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).1)
  obtain ⟨eq, carry⟩ := regroupCarries (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
    (u 0) (u 1) (u 2) (u 3) balance
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true carry,beq_iff_eq.mpr eq⟩

/-- Two triangles of three full adders, on (x,y,z,w) and (x,z,y,w).
    Each adder uses nine AND/inversions and two final positive copies. -/
def regroupColumn : Circuit 12 78 :=
  .gate (8,true) (9,false) (by decide) (by decide) <|
  .gate (8,false) (9,true) (by decide) (by decide) <|
  .gate (12,false) (13,false) (by decide) (by decide) <|
  .gate (14,false) (0,false) (by decide) (by decide) <|
  .gate (14,true) (0,true) (by decide) (by decide) <|
  .gate (15,false) (16,false) (by decide) (by decide) <|
  .gate (8,true) (9,true) (by decide) (by decide) <|
  .gate (14,false) (0,true) (by decide) (by decide) <|
  .gate (18,false) (19,false) (by decide) (by decide) <|
  .gate (17,false) (17,false) (by decide) (by decide) <|
  .gate (20,false) (20,false) (by decide) (by decide) <|
  .gate (10,true) (11,false) (by decide) (by decide) <|
  .gate (10,false) (11,true) (by decide) (by decide) <|
  .gate (23,false) (24,false) (by decide) (by decide) <|
  .gate (25,false) (1,false) (by decide) (by decide) <|
  .gate (25,true) (1,true) (by decide) (by decide) <|
  .gate (26,false) (27,false) (by decide) (by decide) <|
  .gate (10,true) (11,true) (by decide) (by decide) <|
  .gate (25,false) (1,true) (by decide) (by decide) <|
  .gate (29,false) (30,false) (by decide) (by decide) <|
  .gate (28,false) (28,false) (by decide) (by decide) <|
  .gate (31,false) (31,false) (by decide) (by decide) <|
  .gate (21,true) (32,false) (by decide) (by decide) <|
  .gate (21,false) (32,true) (by decide) (by decide) <|
  .gate (34,false) (35,false) (by decide) (by decide) <|
  .gate (36,false) (2,false) (by decide) (by decide) <|
  .gate (36,true) (2,true) (by decide) (by decide) <|
  .gate (37,false) (38,false) (by decide) (by decide) <|
  .gate (21,true) (32,true) (by decide) (by decide) <|
  .gate (36,false) (2,true) (by decide) (by decide) <|
  .gate (40,false) (41,false) (by decide) (by decide) <|
  .gate (39,false) (39,false) (by decide) (by decide) <|
  .gate (42,false) (42,false) (by decide) (by decide) <|
  .gate (8,true) (10,false) (by decide) (by decide) <|
  .gate (8,false) (10,true) (by decide) (by decide) <|
  .gate (45,false) (46,false) (by decide) (by decide) <|
  .gate (47,false) (3,false) (by decide) (by decide) <|
  .gate (47,true) (3,true) (by decide) (by decide) <|
  .gate (48,false) (49,false) (by decide) (by decide) <|
  .gate (8,true) (10,true) (by decide) (by decide) <|
  .gate (47,false) (3,true) (by decide) (by decide) <|
  .gate (51,false) (52,false) (by decide) (by decide) <|
  .gate (50,false) (50,false) (by decide) (by decide) <|
  .gate (53,false) (53,false) (by decide) (by decide) <|
  .gate (9,true) (11,false) (by decide) (by decide) <|
  .gate (9,false) (11,true) (by decide) (by decide) <|
  .gate (56,false) (57,false) (by decide) (by decide) <|
  .gate (58,false) (4,false) (by decide) (by decide) <|
  .gate (58,true) (4,true) (by decide) (by decide) <|
  .gate (59,false) (60,false) (by decide) (by decide) <|
  .gate (9,true) (11,true) (by decide) (by decide) <|
  .gate (58,false) (4,true) (by decide) (by decide) <|
  .gate (62,false) (63,false) (by decide) (by decide) <|
  .gate (61,false) (61,false) (by decide) (by decide) <|
  .gate (64,false) (64,false) (by decide) (by decide) <|
  .gate (54,true) (65,false) (by decide) (by decide) <|
  .gate (54,false) (65,true) (by decide) (by decide) <|
  .gate (67,false) (68,false) (by decide) (by decide) <|
  .gate (69,false) (5,false) (by decide) (by decide) <|
  .gate (69,true) (5,true) (by decide) (by decide) <|
  .gate (70,false) (71,false) (by decide) (by decide) <|
  .gate (54,true) (65,true) (by decide) (by decide) <|
  .gate (69,false) (5,true) (by decide) (by decide) <|
  .gate (73,false) (74,false) (by decide) (by decide) <|
  .gate (72,false) (72,false) (by decide) (by decide) <|
  .gate (75,false) (75,false) (by decide) (by decide) <|
  .stop

private theorem regroupIndices (i : Fin 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by have := i.isLt; omega
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))

def regroupOutput (i : Fin 8) : Fin 78 :=
  ⟨[22, 33, 44, 55, 66, 77, 43, 76][i.val]'(by simpa only [List.length_cons,List.length_nil] using i.isLt),by
    rcases regroupIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

set_option maxHeartbeats 1500000 in
theorem regroupColumnBit (v : Valuation) (i : Fin 8) :
    regroupColumn.evaluate v (regroupOutput i).val =
      regroupStep (fun j => v j.val) (fun j => v (8+j.val)) i := by
  rcases regroupIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change regroupColumn.evaluate v 22 = (addBit (v 8) (v 9) (v 0)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h0 : v 0 <;>
      simp [addBit,h8,h9,h0]
  · change regroupColumn.evaluate v 33 = (addBit (v 10) (v 11) (v 1)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h10 : v 10 <;> cases h11 : v 11 <;> cases h1 : v 1 <;>
      simp [addBit,h10,h11,h1]
  · change regroupColumn.evaluate v 44 = (addBit (addBit (v 8) (v 9) (v 0)).1 (addBit (v 10) (v 11) (v 1)).1 (v 2)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h11 : v 11 <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [addBit,h8,h9,h10,h11,h0,h1,h2]
  · change regroupColumn.evaluate v 55 = (addBit (v 8) (v 10) (v 3)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h10 : v 10 <;> cases h3 : v 3 <;>
      simp [addBit,h8,h10,h3]
  · change regroupColumn.evaluate v 66 = (addBit (v 9) (v 11) (v 4)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h9 : v 9 <;> cases h11 : v 11 <;> cases h4 : v 4 <;>
      simp [addBit,h9,h11,h4]
  · change regroupColumn.evaluate v 77 = (addBit (addBit (v 8) (v 10) (v 3)).1 (addBit (v 9) (v 11) (v 4)).1 (v 5)).2
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h11 : v 11 <;> cases h3 : v 3 <;> cases h4 : v 4 <;> cases h5 : v 5 <;>
      simp [addBit,h8,h9,h10,h11,h3,h4,h5]
  · change regroupColumn.evaluate v 43 = (addBit (addBit (v 8) (v 9) (v 0)).1 (addBit (v 10) (v 11) (v 1)).1 (v 2)).1
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h11 : v 11 <;> cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [addBit,h8,h9,h10,h11,h0,h1,h2]
  · change regroupColumn.evaluate v 76 = (addBit (addBit (v 8) (v 10) (v 3)).1 (addBit (v 9) (v 11) (v 4)).1 (v 5)).1
    simp [regroupColumn,Circuit.evaluate,evaluateAnd,signedValue]
    cases h8 : v 8 <;> cases h9 : v 9 <;> cases h10 : v 10 <;> cases h11 : v 11 <;> cases h3 : v 3 <;> cases h4 : v 4 <;> cases h5 : v 5 <;>
      simp [addBit,h8,h9,h10,h11,h3,h4,h5]

set_option maxRecDepth 1024
attribute [local irreducible] regroupColumn

def regroupWire (w : Wiring 12 base) (i : Fin 8) : Fin (regroupColumn.instantiate w).finish :=
  (regroupColumn.instantiate w).outputWires (regroupOutput i)

private def stateInput (i : Fin 8) : Fin 12 := i.castLE (by decide)

private def dataInput (i : Fin 4) : Fin 12 := i.natAdd 8

theorem regroupEvaluate (w : Wiring 12 base) (v : Valuation) :
    (fun i => (regroupColumn.instantiate w).circuit.evaluate v (regroupWire w i).val) =
      regroupStep (fun i => v (w (stateInput i)).val) (fun i => v (w (dataInput i)).val) := by
  let values : Valuation := fun j => if h : j < 12 then v (w ⟨j,h⟩).val else false
  have reads : Agree w values v := by intro i; simp [values,i.isLt]
  funext i
  have e := regroupColumn.instantiateEvaluate w reads (regroupOutput i)
  change regroupColumn.evaluate values (regroupOutput i).val =
    (regroupColumn.instantiate w).circuit.evaluate v (regroupWire w i).val at e
  rw [← e,regroupColumnBit]
  have state : (fun j : Fin 8 => values j.val) = fun j => v (w (stateInput j)).val := by
    funext j
    exact reads (stateInput j)
  have data : (fun j : Fin 4 => values (8+j.val)) = fun j => v (w (dataInput j)).val := by
    funext j
    exact reads (dataInput j)
  rw [state,data]

private theorem freshRegroup (i : Fin 8) : 12 ≤ (regroupOutput i).val := by
  rcases regroupIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem regroupWireUnique (w : Wiring 12 base) (i j : Fin 8)
    (eq : (regroupWire w i).val = (regroupWire w j).val) : i = j := by
  change ((regroupColumn.instantiate w).outputWires (regroupOutput i)).val =
    ((regroupColumn.instantiate w).outputWires (regroupOutput j)).val at eq
  rw [regroupColumn.instantiateNewIndex w _ (freshRegroup i),
      regroupColumn.instantiateNewIndex w _ (freshRegroup j)] at eq
  have fi := freshRegroup i
  have fj := freshRegroup j
  have h : (regroupOutput i).val = (regroupOutput j).val := by omega
  rcases regroupIndices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases regroupIndices j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Fin.ext (by revert h; decide)

theorem regroupAdvance (w : Wiring 12 base)
    (prior : ∀ row, regroupState row = false ->
      forbidState (fun i => (w (stateInput i)).val) row ∈ f) :
    let q := regroupColumn.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      (∀ row, regroupState row = false -> forbidState (fun i => (regroupWire w i).val) row ∈ g) ∧
      t.cost ≤ 2^8 * ((7*66+3*8+12) * 2^12) := by
  dsimp only
  let q := regroupColumn.instantiate w
  let xs := List.ofFn (fun j => (w j).val)
  have mem (j : Fin 12) : (w j).val ∈ xs := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j.val,by simpa only [xs,List.length_ofFn] using j.isLt,by simp only [xs,List.getElem_ofFn]⟩
  have below (j : Nat) (hm : j ∈ xs) : j < base := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have h : i < 12 := by simpa only [xs,List.length_ofFn] using hi
    have eq : (w ⟨i,h⟩).val = j := by simpa only [xs,List.getElem_ofFn] using he
    exact eq ▸ (w ⟨i,h⟩).isLt
  have tr : KnownTransfer w (fun _ => true) (fun j => xs.contains j) := by
    intro i _
    simpa using mem i
  obtain ⟨g,t,all,cost⟩ := q.circuit.stateColumn (f := f) xs below
    (fun i => (w (stateInput i)).val) (fun i => (regroupWire w i).val)
    (fun s => regroupState s = true) regroupState (fun i => mem (stateInput i))
    (fun i => regroupColumn.instantiateAvailable w tr (regroupOutput i)
      (regroupColumn.availableAll (fun _ => true) (fun _ _ => rfl) _ (regroupOutput i).isLt))
    (fun i => regroupColumn.instantiateFreshOutput w (regroupOutput i) (freshRegroup i))
    (by intro v hv; rw [regroupEvaluate w v]; exact regroupStateClosed _ _ hv)
    (by intro row h; exact prior row (Bool.eq_false_iff.mpr h))
  refine ⟨g,t,all,?_⟩
  have hsize := regroupColumn.instantiateSize w
  have gap : q.finish-base = 66 := by change q.finish+12 = base+78 at hsize; omega
  have len : xs.length = 12 := by simp only [xs,List.length_ofFn]
  rw [gap,len] at cost
  exact cost

/-- Read out two binary proof clauses for one output pair. Neither clause
    is an input premise. State projection uses at most eight split wires. -/
theorem regroupOutputClauses (wires : Fin 8 -> Nat)
    (inj : ∀ i j, wires i = wires j -> i = j)
    (prior : ∀ row, regroupState row = false -> forbidState wires row ∈ f) :
    ∃ g, ∃ t : Trace f g, [(wires 6,false),(wires 7,true)] ∈ g ∧
      [(wires 6,true),(wires 7,false)] ∈ g ∧ t.cost ≤ 13820 := by
  have project (b : Bool) :
      ∃ g, ∃ t : Trace f g, [(wires 6,!b),(wires 7,b)] ∈ g ∧ t.cost ≤ 6910 := by
    let target : List (Fin 8 × Bool) := [(6,!b),(7,b)]
    have pins : ∀ l ∈ target, (if l.1 = 6 then b else !b) = !l.2 := by
      intro l hl
      rcases List.mem_cons.mp hl with h | h
      · rw [h]; simp
      · rw [List.mem_singleton.mp h]; simp
    have denied (s : Fin 8 -> Bool) (h : ∀ l ∈ target, s l.1 = !l.2) :
        regroupState s = false := by
      have vl : s 6 = b := by simpa using h (6,!b) (List.mem_cons_self ..)
      have vr : s 7 = !b := h (7,b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have bad : (s 6 == s 7) = false := by rw [vl,vr]; cases b <;> decide
      simp [regroupState,bad]
    obtain ⟨g,t,hm,cost⟩ := projectStateClause regroupState wires inj prior target
      (fun i => if i = 6 then b else !b) pins denied
    change t.cost+2 ≤ 6912 at cost
    exact ⟨g,t,hm,by omega⟩
  obtain ⟨g,t,hm,cost₁⟩ := project true
  obtain ⟨_,raw,hn,cost₂⟩ := project false
  obtain ⟨h,u,inc,costU⟩ := raw.rebase g t.keep
  refine ⟨h,t.thenDo u,u.keep _ hm,inc _ hn,?_⟩
  rw [Trace.costThen,costU]
  omega

/-- Pure output sequence of the two synchronized word additions. -/
def regroupBits (s : Fin 8 -> Bool) : List (Fin 4 -> Bool) -> List (Bool × Bool)
  | [] => []
  | x::xs =>
    let next := regroupStep s x
    (next 6,next 7) :: regroupBits next xs

/-- The rows are emitted in little-endian order. Both projections are
    the ordinary three-ripple regroupings, not a separate approximation. -/
theorem regroupBitsRipple (xs : List (Fin 4 -> Bool)) (s : Fin 8 -> Bool) :
    let x := xs.map (fun u => u 0)
    let y := xs.map (fun u => u 1)
    let z := xs.map (fun u => u 2)
    let w := xs.map (fun u => u 3)
    (regroupBits s xs).map Prod.fst =
      (Word.ripple (Word.ripple x y (s 0)).1 (Word.ripple z w (s 1)).1 (s 2)).1 ∧
    (regroupBits s xs).map Prod.snd =
      (Word.ripple (Word.ripple x z (s 3)).1 (Word.ripple y w (s 4)).1 (s 5)).1 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    have h := ih (regroupStep s u)
    simp only [List.map_cons, regroupBits, Word.ripple]
    constructor
    · apply congrArg (List.cons _)
      exact h.1
    · apply congrArg (List.cons _)
      exact h.2

/-- Exact chronological wiring of a regroup run. The witness refers
    only to already allocated definition clauses, not to arithmetic
    semantic statements or to the proof of the invariant. -/
inductive RegroupFrames (f : Cnf) : (Fin 8 → Nat) → List (Fin 4 → Nat) → List (Nat × Nat) → Prop
  | nil {prior} : RegroupFrames f prior [] []
  | cons {prior x xs pairs} (ids : Nat → Nat) :
      regroupColumn.Realized f ids →
      (∀ i : Fin 8, ids i.val = prior i) →
      (∀ j : Fin 4, ids (8+j.val) = x j) →
      RegroupFrames f (fun i => ids (regroupOutput i).val) xs pairs →
      RegroupFrames f prior (x::xs) ((ids (regroupOutput 6).val,ids (regroupOutput 7).val)::pairs)

theorem RegroupFrames.mono (h : RegroupFrames f start xs pairs)
    (inc : ∀ c ∈ f, c ∈ g) : RegroupFrames g start xs pairs := by
  induction h with
  | nil => exact .nil
  | cons ids gate seed inputs rest ih => exact .cons ids (gate.mono inc) seed inputs ih

set_option maxHeartbeats 2500000 in
/-- One shared circuit over an arbitrary number of columns. Every pair
    is retained separately and its two equality clauses are emitted on
    the very same output IDs. No assumed word-equality or duplicate
    sum circuit is needed. -/
theorem regroupRunWithFrames (xs : List (Fin 4 -> Nat))
    (inputs : ∀ a ∈ xs, ∀ i, a i < base) (prior : Wiring 8 base)
    (initial : ∀ row, regroupState row = false ->
      forbidState (fun j => (prior j).val) row ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ pairs : List (Nat × Nat),
      finish = base + 66*xs.length ∧ pairs.length = xs.length ∧
      RegroupFrames (p.output []) (fun j => (prior j).val) xs pairs ∧
      (∀ ij ∈ pairs, ij.1 < finish ∧ ij.2 < finish) ∧
      (∀ v : Valuation,
        pairs.map (fun ij => (p.evaluate v ij.1,p.evaluate v ij.2)) =
          regroupBits (fun j => v (prior j).val) (xs.map fun a i => v (a i))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ ij ∈ pairs, [(ij.1,false),(ij.2,true)] ∈ g ∧
          [(ij.1,true),(ij.2,false)] ∈ g) ∧ t.cost ≤ 522204668*xs.length := by
  induction xs generalizing base f with
  | nil =>
    exact ⟨base,.stop,[],by simp,rfl,.nil,(by simp),(by intro v; rfl),f,.nil,(by simp),(by simp [Trace.cost])⟩
  | cons x rest ih =>
    let w : Wiring 12 base := fun j =>
      if h : j.val < 8 then prior ⟨j.val,h⟩
      else
        let i : Fin 4 := ⟨j.val-8,by have := j.isLt; omega⟩
        ⟨x i,inputs x (List.mem_cons_self ..) i⟩
    let q := regroupColumn.instantiate w
    let next := regroupWire w
    have shape : q.finish = base + 66 := by
      have sz := regroupColumn.instantiateSize w
      change q.finish + 12 = base + 78 at sz
      omega
    have old : (fun j : Fin 8 => (w (stateInput j)).val) = fun j => (prior j).val := by
      funext j
      simp [w,stateInput,j.isLt]
    have input : (fun j : Fin 4 => (w (dataInput j)).val) = x := by
      funext j
      have ht : ¬ (8+j.val < 8) := by omega
      simp [w,dataInput,ht]
      congr 1
      exact Fin.ext (Nat.add_sub_cancel_left 8 j.val)
    obtain ⟨middle,t,pruned,szT⟩ := regroupAdvance (f := f) w (by simpa only [old] using initial)
    obtain ⟨withEq,a,left,right,szA⟩ := regroupOutputClauses
      (fun j => (next j).val) (fun i j => regroupWireUnique w i j) pruned
    have oldRest (y : Fin 4 -> Nat) (hm : y ∈ rest) (i : Fin 4) : y i < base :=
      inputs y (List.mem_cons_of_mem _ hm) i
    have newRest (y : Fin 4 -> Nat) (hm : y ∈ rest) (i : Fin 4) : y i < q.finish := by
      have := oldRest y hm i
      omega
    obtain ⟨finish,p,tail,sz,len,frames,hBound,ev,endCnf,u,last,szU⟩ := ih newRest next (fun row bad => a.keep _ (pruned row bad))
    let seq := q.circuit.thenDo p
    have keepQ : (regroupColumn.instantiate w).finish ≤ finish := by
      change q.finish ≤ finish
      omega
    let both : Nat × Nat := ((next 6).val,(next 7).val)
    let gates := p.output (q.circuit.output f)
    have same : seq.output f = gates := q.circuit.outputThen p f
    obtain ⟨g1,t1,inc1,c1⟩ := (t.thenDo a).rebase gates (p.keep _)
    have future : ∀ c, c ∈ p.output withEq -> c ∈ g1 :=
      p.outputSub (q.circuit.output f) withEq g1 t1.keep inc1
    obtain ⟨g2,t2,inc2,c2⟩ := u.rebase g1 future
    refine ⟨finish,seq,both::tail,?_,?_,?_,?_,?_,g2,same.symm ▸ t1.thenDo t2,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp [len]
    · have gatesOut : seq.output [] = p.output (q.circuit.output []) := q.circuit.outputThen p []
      have midKeep (c : Clause) (hc : c ∈ q.circuit.output []) : c ∈ seq.output [] :=
        gatesOut.symm ▸ p.keep _ _ hc
      have restKeep (c : Clause) (hc : c ∈ p.output []) : c ∈ seq.output [] :=
        gatesOut.symm ▸ p.outputSub (q.circuit.output []) [] (p.output (q.circuit.output []))
          (fun _ h => h) (by simp) c hc
      have gate : regroupColumn.Realized (seq.output []) q.ids :=
        (regroupColumn.instantiateRealized w []).mono midKeep
      have cid (i : Fin 8) : q.ids i.val = (prior i).val := by
        have hi : i.val < 12 := by have := i.isLt; omega
        have ev := regroupColumn.instantiateOldOutput w ⟨i.val,by omega⟩ hi
        show q.ids i.val = _
        simp only [Instance.ids,show i.val < 78 by have := i.isLt; omega,dif_pos]
        exact ev.trans (congrFun old i)
      have inid (j : Fin 4) : q.ids (8+j.val) = x j := by
        have hj : 8+j.val < 12 := by have := j.isLt; omega
        have ev := regroupColumn.instantiateOldOutput w ⟨8+j.val,by omega⟩ hj
        simp only [Instance.ids,show 8+j.val < 78 by have := j.isLt; omega,dif_pos]
        exact ev.trans (congrFun input j)
      have outid (j : Fin 8) : q.ids (regroupOutput j).val = (next j).val := by
        simp [Instance.ids,(regroupOutput j).isLt,next,regroupWire,q]
      have e : (fun j => q.ids (regroupOutput j).val) = fun j => (next j).val := funext outid
      have left := RegroupFrames.cons q.ids gate cid inid
        (e.symm ▸ frames.mono restKeep)
      simpa [both,outid] using left
    · intro ij hm
      rcases List.mem_cons.mp hm with e | m
      · subst ij
        change (next 6).val < finish ∧ (next 7).val < finish
        exact ⟨Nat.lt_of_lt_of_le (next 6).isLt keepQ,Nat.lt_of_lt_of_le (next 7).isLt keepQ⟩
      · exact hBound ij m
    · intro v
      let pre := q.circuit.evaluate v
      have hseq : seq.evaluate v = p.evaluate pre := q.circuit.evaluateThen p v
      rw [hseq]
      simp only [List.map_cons,regroupBits]
      have step := regroupEvaluate w v
      change (fun j => pre (next j).val) =
        regroupStep (fun i => v ((fun j => (w (stateInput j)).val) i))
          (fun i => v ((fun j => (w (dataInput j)).val) i)) at step
      rw [old,input] at step
      have stepL := congrFun step 6
      have stepR := congrFun step 7
      have oldL : p.evaluate pre both.1 = pre (next 6).val := p.evaluateBelow pre (next 6).isLt
      have oldR : p.evaluate pre both.2 = pre (next 7).val := p.evaluateBelow pre (next 7).isLt
      change (p.evaluate pre both.1,p.evaluate pre both.2) :: _ = _
      rw [oldL,oldR,stepL,stepR,ev pre,step]
      have readRest : (rest.map fun y i => pre (y i)) = (rest.map fun y i => v (y i)) := by
        apply List.map_congr_left
        intro y hy
        funext i
        exact q.circuit.evaluateBelow v (oldRest y hy i)
      rw [readRest]
    · intro ij hm
      rcases List.mem_cons.mp hm with e | m
      · subst ij
        exact ⟨t2.keep _ (inc1 _ left),t2.keep _ (inc1 _ right)⟩
      · exact ⟨inc2 _ (last ij m).1,inc2 _ (last ij m).2⟩
    · have hcast : (same.symm ▸ t1.thenDo t2 : Trace (seq.output f) g2).cost = (t1.thenDo t2).cost := by
        generalize t1.thenDo t2 = trace
        generalize seq.output f = other at same ⊢
        subst other
        rfl
      rw [hcast,Trace.costThen,c1,c2,Trace.costThen]
      change t.cost ≤ 522190848 at szT
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem regroupRun (xs : List (Fin 4 -> Nat))
    (inputs : ∀ a ∈ xs, ∀ i, a i < base) (prior : Wiring 8 base)
    (initial : ∀ row, regroupState row = false ->
      forbidState (fun j => (prior j).val) row ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ pairs : List (Nat × Nat),
      finish = base + 66*xs.length ∧ pairs.length = xs.length ∧
      (∀ ij ∈ pairs, ij.1 < finish ∧ ij.2 < finish) ∧
      (∀ v : Valuation,
        pairs.map (fun ij => (p.evaluate v ij.1,p.evaluate v ij.2)) =
          regroupBits (fun j => v (prior j).val) (xs.map fun a i => v (a i))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (∀ ij ∈ pairs, [(ij.1,false),(ij.2,true)] ∈ g ∧
          [(ij.1,true),(ij.2,false)] ∈ g) ∧ t.cost ≤ 522204668*xs.length := by
  obtain ⟨fini,p,pairs,sz,len,_,rng,ev,g,t,all,tc⟩ := regroupRunWithFrames xs inputs prior initial
  exact ⟨fini,p,pairs,sz,len,rng,ev,g,t,all,tc⟩

/-- Generate word regrouping as an ER emission. Its only seed premise is
    the ordinary zero-unit wire; the original word inputs may alias. -/
theorem emitRegroupWordsWithFrames (xs : List (Fin 4 -> Nat))
    (inputs : ∀ a ∈ xs, ∀ i, a i < base) (hf : Bounded base f)
    (zero : Fin base) (hz : [(zero.val,false)] ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ pairs : List (Nat × Nat),
      finish = base + 66*xs.length ∧ pairs.length = xs.length ∧
      (∀ ij ∈ pairs, ij.1 < finish ∧ ij.2 < finish) ∧
      (∀ v : Valuation, v zero.val = false ->
        pairs.map (fun ij => (p.evaluate v ij.1,p.evaluate v ij.2)) =
          regroupBits (fun _ => false) (xs.map fun a i => v (a i))) ∧
      ∃ g, ∃ out : Emission f g, Bounded finish g ∧
        RegroupFrames g (fun _ => zero.val) xs pairs ∧
        (∀ ij ∈ pairs, [(ij.1,false),(ij.2,true)] ∈ g ∧
          [(ij.1,true),(ij.2,false)] ∈ g) ∧
        out.cost ≤ 256 + 522204734*xs.length := by
  let prior : Wiring 8 base := fun _ => zero
  obtain ⟨stem,t,ini,n⟩ := seedStateFromUnits regroupState (fun _ => false)
    (by decide) (fun j => (prior j).val) (fun _ => hz)
  obtain ⟨finish,p,ps,shape,len,frames,hBound,ev,g,u,all,sz⟩ := regroupRunWithFrames xs inputs prior ini
  obtain ⟨g1,t1,inc1,c1⟩ := t.rebase (p.output f) (p.keep _)
  have next : ∀ c ∈ p.output stem, c ∈ g1 := p.outputSub f stem g1 t1.keep inc1
  obtain ⟨g2,u1,inc2,c2⟩ := u.rebase g1 next
  obtain ⟨safe,v,outBound,c3,inc3⟩ := (t1.thenDo u1).keepArena (p.outputBound hf)
  let out := (p.emit hf).append (.batch v .nil)
  refine ⟨finish,p,ps,shape,len,hBound,?_,safe,out,outBound,?_,?_,?_⟩
  · intro v e
    simpa [prior,e] using ev v
  · exact frames.mono (fun cl hc =>
      v.keep _ (p.outputSub f [] (p.output f) (fun _ h => h) (by simp) cl hc))
  · intro ij h
    obtain ⟨l,r⟩ := hBound ij h
    constructor
    · apply inc3 _ (inc2 _ (all ij h).1)
      intro c hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · apply inc3 _ (inc2 _ (all ij h).2)
      intro c hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  · have gates := p.emitCost hf
    unfold out
    rw [Emission.costAppend]
    simp only [Emission.cost,Nat.add_zero,c3,Trace.costThen,c1,c2]
    change t.cost ≤ 256 at n
    omega

/-- Generate word regrouping as an ER emission. Its only seed premise is
    the ordinary zero-unit wire; the original word inputs may alias. -/
theorem emitRegroupWords (xs : List (Fin 4 -> Nat))
    (inputs : ∀ a ∈ xs, ∀ i, a i < base) (hf : Bounded base f)
    (zero : Fin base) (hz : [(zero.val,false)] ∈ f) :
    ∃ finish, ∃ p : Circuit base finish, ∃ pairs : List (Nat × Nat),
      finish = base + 66*xs.length ∧ pairs.length = xs.length ∧
      (∀ ij ∈ pairs, ij.1 < finish ∧ ij.2 < finish) ∧
      (∀ v : Valuation, v zero.val = false ->
        pairs.map (fun ij => (p.evaluate v ij.1,p.evaluate v ij.2)) =
          regroupBits (fun _ => false) (xs.map fun a i => v (a i))) ∧
      ∃ g, ∃ out : Emission f g, Bounded finish g ∧
        (∀ ij ∈ pairs, [(ij.1,false),(ij.2,true)] ∈ g ∧
          [(ij.1,true),(ij.2,false)] ∈ g) ∧
        out.cost ≤ 256 + 522204734*xs.length := by
  obtain ⟨fini,p,pairs,sz,len,rng,ev,g,e,hg,_,eq,tc⟩ := emitRegroupWordsWithFrames xs inputs hf zero hz
  exact ⟨fini,p,pairs,sz,len,rng,ev,g,e,hg,eq,tc⟩

end HittingXor.ER
