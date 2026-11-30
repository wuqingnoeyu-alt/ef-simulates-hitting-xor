import HittingXor.StateClauses
import HittingXor.CircuitWiring
import HittingXor.Words

namespace HittingXor.ER

/-- A column of two ripple adders, with the addend inputs exchanged.
    Wires 13, 14 are the left sum and carry; 24, 25 are the right pair. -/
def commuteColumn : Circuit 4 26 :=
  .gate (0,true) (1,false) (by decide) (by decide) <|
  .gate (0,false) (1,true) (by decide) (by decide) <|
  .gate (4,false) (5,false) (by decide) (by decide) <|
  .gate (6,false) (2,false) (by decide) (by decide) <|
  .gate (6,true) (2,true) (by decide) (by decide) <|
  .gate (7,false) (8,false) (by decide) (by decide) <|
  .gate (0,true) (1,true) (by decide) (by decide) <|
  .gate (6,false) (2,true) (by decide) (by decide) <|
  .gate (10,false) (11,false) (by decide) (by decide) <|
  .gate (9,false) (9,false) (by decide) (by decide) <|
  .gate (12,false) (12,false) (by decide) (by decide) <|
  .gate (1,true) (0,false) (by decide) (by decide) <|
  .gate (1,false) (0,true) (by decide) (by decide) <|
  .gate (15,false) (16,false) (by decide) (by decide) <|
  .gate (17,false) (3,false) (by decide) (by decide) <|
  .gate (17,true) (3,true) (by decide) (by decide) <|
  .gate (18,false) (19,false) (by decide) (by decide) <|
  .gate (1,true) (0,true) (by decide) (by decide) <|
  .gate (17,false) (3,true) (by decide) (by decide) <|
  .gate (21,false) (22,false) (by decide) (by decide) <|
  .gate (20,false) (20,false) (by decide) (by decide) <|
  .gate (23,false) (23,false) (by decide) (by decide) .stop

private def sumBit (a b c : Bool) : Bool := xor (xor a b) c
private def carryBit (a b c : Bool) : Bool := (a && b) || (xor a b && c)

theorem commuteColumnBits (v : Valuation) :
    commuteColumn.evaluate v 13 = sumBit (v 0) (v 1) (v 2) ∧
    commuteColumn.evaluate v 14 = carryBit (v 0) (v 1) (v 2) ∧
    commuteColumn.evaluate v 24 = sumBit (v 1) (v 0) (v 3) ∧
    commuteColumn.evaluate v 25 = carryBit (v 1) (v 0) (v 3) := by
  cases ha : v 0 <;> cases hb : v 1 <;> cases hc : v 2 <;> cases hd : v 3 <;>
    simp [commuteColumn,Circuit.evaluate,evaluateAnd,signedValue,sumBit,carryBit,ha,hb,hc,hd]

/-- The two binary clauses that assert equality, without a helper gate. -/
def equalClause (a b : Nat) (bit : Bool) : Clause := [(a,bit),(b,!bit)]

def EqIn (f : Cnf) (a b : Nat) : Prop :=
  forall bit : Bool, equalClause a b bit ∈ f

def commWire (w : Wiring 4 base) (i : Fin 26) : Nat :=
  ((commuteColumn.instantiate w).outputWires i).val

private def leftOutput (carry : Bool) : Fin 26 := if carry then 14 else 13
private def rightOutput (carry : Bool) : Fin 26 := if carry then 25 else 24

/-- Produce all four clauses of a commutativity column, using only the
    previous pair of carry-equivalence clauses. -/
theorem commuteColumnAdvance (w : Wiring 4 base) (old : EqIn f (w 2).val (w 3).val) :
    let q := commuteColumn.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      (forall carry : Bool, EqIn g (commWire w (leftOutput carry))
        (commWire w (rightOutput carry))) ∧ t.cost ≤ 11000 := by
  dsimp only
  let q := commuteColumn.instantiate w
  let xs := [(w 0).val,(w 1).val,(w 2).val,(w 3).val]
  have finCases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; omega
    rcases h with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hx (j : Nat) (hm : j ∈ xs) : j < base := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact (w _).isLt
  have transfer : KnownTransfer w (fun _ => true) (fun j => xs.contains j) := by
    intro j _
    rcases finCases j with h | h | h | h <;> subst j <;> simp [xs]
  have avail (carry : Bool) :
      q.circuit.available (fun j => xs.contains j) (commWire w (leftOutput carry)) = true ∧
      q.circuit.available (fun j => xs.contains j) (commWire w (rightOutput carry)) = true := by
    constructor <;> apply commuteColumn.instantiateAvailable w transfer
    all_goals cases carry <;> decide
  have freshOut (carry : Bool) :
      base ≤ commWire w (leftOutput carry) ∧ base ≤ commWire w (rightOutput carry) := by
    constructor <;> apply commuteColumn.instantiateFreshOutput w
    all_goals cases carry <;> decide
  have equalOut (v : Valuation) (carry : Bool) (he : v (w 2).val = v (w 3).val) :
      q.circuit.evaluate v (commWire w (leftOutput carry)) =
        q.circuit.evaluate v (commWire w (rightOutput carry)) := by
    let vals : Valuation := fun j => if h : j < 4 then v (w ⟨j,h⟩).val else false
    have ag : Agree w vals v := by intro j; simp [vals,j.isLt]
    have l := commuteColumn.instantiateEvaluate w ag (leftOutput carry)
    have r := commuteColumn.instantiateEvaluate w ag (rightOutput carry)
    change commuteColumn.evaluate vals (leftOutput carry).val = q.circuit.evaluate v (commWire w (leftOutput carry)) at l
    change commuteColumn.evaluate vals (rightOutput carry).val = q.circuit.evaluate v (commWire w (rightOutput carry)) at r
    rw [← l, ← r]
    have eq : vals 2 = vals 3 := he
    obtain ⟨s,c,t,d⟩ := commuteColumnBits vals
    cases carry
    · change commuteColumn.evaluate vals 13 = commuteColumn.evaluate vals 24
      rw [s,t,eq]
      cases ha : vals 0 <;> cases hb : vals 1 <;> simp [sumBit,ha,hb]
    · change commuteColumn.evaluate vals 14 = commuteColumn.evaluate vals 25
      rw [c,d,eq]
      cases ha : vals 0 <;> cases hb : vals 1 <;> simp [carryBit,ha,hb]
  have row (carry sgn : Bool) :
      ∃ g, ∃ t : Trace (q.circuit.output f) g,
        equalClause (commWire w (leftOutput carry)) (commWire w (rightOutput carry)) sgn ∈ g ∧
        t.cost ≤ 2750 := by
    let l := commWire w (leftOutput carry)
    let r := commWire w (rightOutput carry)
    let c := equalClause l r sgn
    have table (v : Valuation) : q.circuit.closesLocal f (fun j => xs.contains j) v c 2 := by
      by_cases matchCarry : v (w 2).val = v (w 3).val
      · have eq := equalOut v carry matchCarry
        by_cases hs : q.circuit.evaluate v l = sgn
        · exact Or.inl ⟨l,(freshOut carry).1,(avail carry).1,by simp [c,equalClause,hs]⟩
        · have hr : q.circuit.evaluate v r = (!sgn) := by
            change q.circuit.evaluate v l = q.circuit.evaluate v r at eq
            rw [← eq]
            cases h : q.circuit.evaluate v l <;> cases sgn <;> simp_all
          exact Or.inl ⟨r,(freshOut carry).2,(avail carry).2,by simp [c,equalClause,hr]⟩
      · let seen := v (w 3).val
        have noLeft : v (w 2).val = (!seen) := by
          change v (w 2).val ≠ seen at matchCarry
          cases h1 : v (w 2).val <;> cases h2 : seen <;> simp_all
        refine Or.inr ⟨equalClause (w 2).val (w 3).val seen,old seen,by simp [equalClause],?_⟩
        intro lit hm
        simp only [equalClause,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl
        · change q.circuit.available (fun j => xs.contains j) (w 2).val = true ∧
            q.circuit.evaluate v (w 2).val = (!seen)
          rw [q.circuit.availableBelow _ (w 2).isLt, q.circuit.evaluateBelow _ (w 2).isLt]
          simp [xs,noLeft]
        · change q.circuit.available (fun j => xs.contains j) (w 3).val = true ∧
            q.circuit.evaluate v (w 3).val = !(!seen)
          rw [q.circuit.availableBelow _ (w 3).isLt, q.circuit.evaluateBelow _ (w 3).isLt]
          simp [xs,seen]
    obtain ⟨g,t,hm,sz⟩ := q.circuit.emitLocalFrom xs hx table
    have eq := commuteColumn.instantiateSize w
    have gap : q.finish-base = 22 := by change q.finish+4 = base+26 at eq; omega
    simp [xs,gap] at sz
    exact ⟨g,t,hm,by omega⟩
  let clause (carry sgn : Bool) :=
    equalClause (commWire w (leftOutput carry)) (commWire w (rightOutput carry)) sgn
  let cs := [clause false false,clause false true,clause true false,clause true true]
  have entries (c : Clause) (hm : c ∈ cs) :
      ∃ g, ∃ t : Trace (q.circuit.output f) g, c ∈ g ∧ t.cost ≤ 2750 := by
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact row false false
    · exact row false true
    · exact row true false
    · exact row true true
  obtain ⟨g,t,all,sz⟩ := deriveBatch (q.circuit.output f) cs 2750 entries
  refine ⟨g,t,?_,?_⟩
  · intro carry sgn
    apply all (clause carry sgn)
    cases carry <;> cases sgn <;> simp only [cs, List.mem_cons, true_or, or_true]
  · change t.cost ≤ 4 * 2750 at sz
    exact sz


private def pairRead (v : Valuation) (xs : List (Nat × Nat)) (right : Bool) : List Bool :=
  xs.map fun p => v (if right then p.2 else p.1)

private def observe (v : Valuation) (sums : List (Nat × Nat)) (last : Nat × Nat)
    (right : Bool) : List Bool × Bool :=
  (pairRead v sums right,v (if right then last.2 else last.1))

private theorem readCongr (v w : Valuation) (xs : List (Nat × Nat)) (bound : Nat)
    (good : forall p, p ∈ xs -> p.1 < bound ∧ p.2 < bound)
    (same : forall j, j < bound -> v j = w j) (right : Bool) :
    pairRead v xs right = pairRead w xs right := by
  unfold pairRead
  apply List.map_congr_left
  intro p hp
  obtain ⟨ha,hb⟩ := good p hp
  cases right
  · exact same _ ha
  · exact same _ hb

private theorem sumAsAddBit (a b c : Bool) : sumBit a b c = (addBit a b c).1 := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem carryAsAddBit (a b c : Bool) : carryBit a b c = (addBit a b c).2 := by
  cases a <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 1000000 in
/-- Real two-word commutativity: all sum and final-carry equalities are
    DERIVED in ER, not assumed at intermediate positions. Initial carries
    may be equal independently of their value. The semantic part ties the
    reported wires to the two separately evaluated ripple additions. -/
theorem commuteWord (xs : List (Nat × Nat))
    (bounded : forall xy, xy ∈ xs -> xy.1 < base ∧ xy.2 < base)
    (seedL seedR : Fin base) (initial : EqIn f seedL.val seedR.val) :
    ∃ finish, ∃ p : Circuit base finish,
    ∃ sums : List (Nat × Nat), ∃ lastL lastR : Fin finish,
      finish = base + 22*xs.length ∧ sums.length = xs.length ∧
      (forall v, observe (p.evaluate v) sums (lastL.val,lastR.val) false =
          Word.ripple (pairRead v xs false) (pairRead v xs true) (v seedL.val) ∧
        observe (p.evaluate v) sums (lastL.val,lastR.val) true =
          Word.ripple (pairRead v xs true) (pairRead v xs false) (v seedR.val)) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        (forall ab, ab ∈ sums -> EqIn g ab.1 ab.2) ∧
        EqIn g lastL.val lastR.val ∧ t.cost ≤ 11000*xs.length := by
  induction xs generalizing base f with
  | nil =>
    exact ⟨base,.stop,[],seedL,seedR,by simp,rfl,by intro; exact ⟨rfl,rfl⟩,
      f,.nil,by simp,initial,by simp [Trace.cost]⟩
  | cons xy rest ih =>
    let a : Fin base := ⟨xy.1,(bounded _ (List.mem_cons_self ..)).1⟩
    let b : Fin base := ⟨xy.2,(bounded _ (List.mem_cons_self ..)).2⟩
    let wires : Wiring 4 base := fun j =>
      if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then seedL else seedR
    let col := commuteColumn.instantiate wires
    let sL := col.outputWires (leftOutput false)
    let sR := col.outputWires (rightOutput false)
    let cL := col.outputWires (leftOutput true)
    let cR := col.outputWires (rightOutput true)
    obtain ⟨middle,t,proved,stepCost⟩ :=
      commuteColumnAdvance (f := f) wires initial
    have colSize : col.finish = base+22 := by
      have eq := commuteColumn.instantiateSize wires
      change col.finish+4 = base+26 at eq
      omega
    have restBound2 (ab : Nat × Nat) (hm : ab ∈ rest) : ab.1 < base ∧ ab.2 < base :=
      bounded ab (List.mem_cons_of_mem _ hm)
    have restBound (ab : Nat × Nat) (hm : ab ∈ rest) : ab.1 < col.finish ∧ ab.2 < col.finish := by
      obtain ⟨h1,h2⟩ := restBound2 ab hm
      exact ⟨by omega,by omega⟩
    obtain ⟨finish,p,sums,lastL,lastR,sz,hlen,isRipple,tail,u,hsums,hcarry,hcost⟩ :=
      ih restBound cL cR (proved true)
    let gates := p.output (col.circuit.output f)
    obtain ⟨g1,t1,inc1,cost1⟩ := t.rebase gates (p.keep _)
    have future : forall c, c ∈ p.output middle -> c ∈ g1 :=
      p.outputSub (col.circuit.output f) middle g1 t1.keep inc1
    obtain ⟨g2,t2,inc2,cost2⟩ := u.rebase g1 future
    let seq := col.circuit.thenDo p
    have heq : seq.output f = gates := col.circuit.outputThen p f
    refine ⟨finish,seq,(sL.val,sR.val)::sums,lastL,lastR,?_,?_,?_,
      g2,heq.symm ▸ t1.thenDo t2,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp [hlen]
    · intro v
      let pre := col.circuit.evaluate v
      have hseq : seq.evaluate v = p.evaluate pre := col.circuit.evaluateThen p v
      let vals : Valuation := fun j => if h : j < 4 then v (wires ⟨j,h⟩).val else false
      have ag : Agree wires vals v := by intro j; simp [vals,j.isLt]
      obtain ⟨hsl,hcl,hsr,hcr⟩ := commuteColumnBits vals
      have sl : pre sL.val = (addBit (v a.val) (v b.val) (v seedL.val)).1 := by
        have z := commuteColumn.instantiateEvaluate wires ag (leftOutput false)
        change commuteColumn.evaluate vals 13 = pre sL.val at z
        rw [← z,hsl,sumAsAddBit]
        rfl
      have sr : pre sR.val = (addBit (v b.val) (v a.val) (v seedR.val)).1 := by
        have z := commuteColumn.instantiateEvaluate wires ag (rightOutput false)
        change commuteColumn.evaluate vals 24 = pre sR.val at z
        rw [← z,hsr,sumAsAddBit]
        rfl
      have cl : pre cL.val = (addBit (v a.val) (v b.val) (v seedL.val)).2 := by
        have z := commuteColumn.instantiateEvaluate wires ag (leftOutput true)
        change commuteColumn.evaluate vals 14 = pre cL.val at z
        rw [← z,hcl,carryAsAddBit]
        rfl
      have cr : pre cR.val = (addBit (v b.val) (v a.val) (v seedR.val)).2 := by
        have z := commuteColumn.instantiateEvaluate wires ag (rightOutput true)
        change commuteColumn.evaluate vals 25 = pre cR.val at z
        rw [← z,hcr,carryAsAddBit]
        rfl
      have hread (right : Bool) : pairRead pre rest right = pairRead v rest right :=
        readCongr pre v rest base restBound2 (fun j hj => col.circuit.evaluateBelow v hj) right
      have firstL := p.evaluateBelow pre sL.isLt
      have firstR := p.evaluateBelow pre sR.isLt
      obtain ⟨rl,rr⟩ := isRipple pre
      rw [hread false,hread true,cl] at rl
      rw [hread false,hread true,cr] at rr
      rw [hseq]
      constructor
      · change (p.evaluate pre sL.val :: (observe (p.evaluate pre) sums (lastL.val,lastR.val) false).1,
          (observe (p.evaluate pre) sums (lastL.val,lastR.val) false).2) = _
        rw [firstL,sl,rl]
        rfl
      · change (p.evaluate pre sR.val :: (observe (p.evaluate pre) sums (lastL.val,lastR.val) true).1,
          (observe (p.evaluate pre) sums (lastL.val,lastR.val) true).2) = _
        rw [firstR,sr,rr]
        rfl
    · intro ab hm sgn
      rcases List.mem_cons.mp hm with h | h
      · subst ab
        exact t2.keep _ (inc1 _ (proved false sgn))
      · exact inc2 _ (hsums _ h sgn)
    · intro sgn
      exact inc2 _ (hcarry sgn)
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
