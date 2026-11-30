import HittingXor.BoundedGates
import HittingXor.RegroupWiring

namespace HittingXor.ER

/-- The seven actual gates in each cap comparator lane. The low-bit
    test is duplicated by the source layout, not collapsed by renaming. -/
def capLane (s : Bool) : Circuit 3 10 :=
  .gate (0,!s) (1,s) (by simp) (by simp) <|
  .gate (0,s) (1,!s) (by simp) (by simp) <|
  .gate (0,!s) (1,s) (by simp) (by simp) <|
  .gate (4,false) (5,false) (by decide) (by decide) <|
  .gate (6,true) (2,true) (by decide) (by decide) <|
  .gate (3,false) (7,false) (by decide) (by decide) <|
  .gate (8,false) (8,false) (by decide) (by decide) .stop

theorem capLaneBit (s : Bool) (v : Valuation) :
    (capLane s).evaluate v 9 =
      Word.leColumn (signedValue v (0,s)) (signedValue v (1,s)) (v 2) := by
  cases s <;> cases a : v 0 <;> cases b : v 1 <;> cases c : v 2 <;>
    simp [capLane,Circuit.evaluate,evaluateAnd,signedValue,Word.leColumn,a,b,c]

def capLaneIds (lane : Fin 3) (j : Nat) : Nat :=
  (if lane.val = 0 then [8,10,2,29,30,31,32,33,34,61]
    else if lane.val = 1 then [9,10,3,35,36,37,38,39,40,62]
    else [16,25,4,41,42,43,44,45,46,63])[j]?.getD 0

private theorem capLaneCases (lane : Fin 3) : lane = 0 ∨ lane = 1 ∨ lane = 2 := by
  have h : lane.val = 0 ∨ lane.val = 1 ∨ lane.val = 2 := by have := lane.isLt; omega
  exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

private theorem capLaneRows (lane : Fin 3) :
    ((capLane (decide (lane.val < 2))).definitionRows (capLaneIds lane)).all
      (fun c => (boundedColumn.definitionRows id).contains c) = true := by
  rcases capLaneCases lane with rfl|rfl|rfl <;> decide

theorem boundedRealizedCapLane (ids : Nat → Nat) (lane : Fin 3)
    (defs : boundedColumn.Realized f ids) :
    (capLane (decide (lane.val < 2))).Realized f (ids ∘ capLaneIds lane) := by
  apply (Circuit.realizedIffRows _ _ _).mpr
  intro c hc
  rw [Circuit.definitionRowsRename] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact (Circuit.realizedIffRows _ _ _).mp defs _ (by
    rw [show ids = ids ∘ id by rfl,Circuit.definitionRowsRename]
    apply List.mem_map.mpr
    exact ⟨d,by simpa using (List.all_eq_true.mp (capLaneRows lane)) d hd,rfl⟩)

theorem capLaneLast (i : Fin 3) :
    capLaneIds i 9 = (boundedOutput ⟨i.val+2,by have := i.isLt; omega⟩).val := by
  rcases capLaneCases i with rfl|rfl|rfl <;> decide

def capLanePins (s : Bool) (ids : Nat → Nat) (j : Nat) : Lit :=
  (ids j,if j < 2 then s else true)

theorem capLaneRealizedSigned (s : Bool) (ids : Nat → Nat)
    (p : (capLane s).Realized f ids) :
    (capLane true).SignedRealized f (capLanePins s ids) := by
  cases s <;> simpa [capLane,Circuit.SignedRealized,Circuit.Realized,capLanePins,Lit.phase] using p

/-- Transport the final flag between two physical comparator columns.
    The sum lane can have complemented input wires. The caller supplies
    their signed equality, not a direct flag-equivalence premise. -/
theorem capLaneCongruence (sa sb : Bool) (l r : Nat → Nat) (conds : Clause)
    (left : (capLane sa).Realized f l) (right : (capLane sb).Realized f r)
    (range : ∀ j, 3 ≤ j → j < 10 → l j ≠ r j ∧
      ∀ d ∈ conds, d.1 ≠ l j ∧ d.1 ≠ r j)
    (v : Valuation) (fixed : ∀ d ∈ conds, v d.1 = !d.2)
    (a : GuardedLitEq f conds (l 0,sa) (r 0,sb))
    (b : GuardedLitEq f conds (l 1,sa) (r 1,sb))
    (prior : GuardedWireEq f conds (l 2) (r 2)) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds (l 9) (r 9) ∧
      t.cost ≤ 7*(2*((3*(conds.length+3)+3)*16)+1) := by
  obtain ⟨g,t,all,tc⟩ := (capLane true).signedCongruence
    (capLanePins sa l) (capLanePins sb r) conds
    (capLaneRealizedSigned _ _ left) (capLaneRealizedSigned _ _ right) range v fixed (by
      intro j hj
      have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases e with rfl|rfl|rfl
      · exact a
      · exact b
      · exact GuardedLitEq.fromWire prior)
  exact ⟨g,t,GuardedLitEq.toWire (all 9 (by decide)),by simpa [Nat.mul_comm] using tc⟩


inductive CapRipple (f : Cnf) (lo hi : Nat) : Nat → List (Lit × Lit) → Nat → Prop
  | nil : CapRipple f lo hi flag [] flag
  | cons (ids : Nat → Nat) (s : Bool) :
      (capLane s).Realized f ids →
      (∀ j, 3 ≤ j → j < 10 → lo ≤ ids j ∧ ids j < hi) →
      CapRipple f lo hi (ids 9) rest out →
      CapRipple f lo hi (ids 2) (((ids 0,s),(ids 1,s))::rest) out

theorem CapRipple.retain (p : CapRipple f lo hi prev xs out)
    (carryClauses : ∀ c ∈ f, c ∈ g) (lower : l ≤ lo) (upper : hi ≤ h) :
    CapRipple g l h prev xs out := by
  induction p with
  | nil => exact .nil
  | cons ids s real fresh _ ih =>
    exact .cons ids s (real.mono carryClauses)
      (fun j a b => let t := fresh j a b; ⟨Nat.le_trans lower t.1,Nat.lt_of_lt_of_le t.2 upper⟩) ih

set_option maxRecDepth 4096 in
/-- Align whole flag words at the actual comparator flags. Fixed-size
    cuts per column prevent an exponential cut across the word. -/
theorem CapRipple.congruence
    (p : CapRipple f loA hiA prevA xs outA)
    (q : CapRipple f loB hiB prevB ys outB)
    (disjoint : hiA ≤ loB ∨ hiB ≤ loA)
    (conds : Clause) (v : Valuation)
    (fixed : ∀ d ∈ conds, v d.1 = !d.2)
    (outside : ∀ d ∈ conds, (d.1 < loA ∨ hiA ≤ d.1) ∧ (d.1 < loB ∨ hiB ≤ d.1))
    (initial : GuardedWireEq f conds prevA prevB)
    (inputs : AlignedWires (fun (a b : Lit × Lit) =>
      GuardedLitEq f conds a.1 b.1 ∧ GuardedLitEq f conds a.2 b.2) xs ys) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g conds outA outB ∧
      t.cost ≤ 7*(2*((3*(conds.length+3)+3)*16)+1)*xs.length := by
  cases inputs with
  | nil =>
    cases p; cases q
    exact ⟨f,.nil,initial,by simp [Trace.cost]⟩
  | @cons x y xs ys pair tail =>
    cases p with
    | cons lid lsign left lrange more =>
      cases q with
      | cons rid rsign right rrange rest =>
        have safe (j : Nat) (a : 3 ≤ j) (b : j < 10) : lid j ≠ rid j ∧
            ∀ d ∈ conds, d.1 ≠ lid j ∧ d.1 ≠ rid j := by
          obtain ⟨l1,l2⟩ := lrange j a b
          obtain ⟨r1,r2⟩ := rrange j a b
          constructor
          · rcases disjoint with h|h <;> omega
          · intro d hd
            obtain ⟨l,r⟩ := outside d hd
            constructor
            · rcases l with h|h <;> omega
            · rcases r with h|h <;> omega
        obtain ⟨mid,t,head,tc⟩ := capLaneCongruence lsign rsign lid rid conds left right safe v fixed
          pair.1 pair.2 initial
        obtain ⟨g,u,last,uc⟩ := CapRipple.congruence
          (more.retain t.keep (Nat.le_refl _) (Nat.le_refl _))
          (rest.retain t.keep (Nat.le_refl _) (Nat.le_refl _)) disjoint conds v fixed outside head
          (tail.mono (fun _ _ p => ⟨p.1.keep t,p.2.keep t⟩))
        refine ⟨g,t.thenDo u,last,?_⟩
        rw [Trace.costThen,List.length_cons,Nat.mul_succ,Nat.add_comm t.cost]
        exact Nat.add_le_add uc tc
termination_by xs.length
decreasing_by simp_wf; subst_vars; simp


theorem capLaneInternal (lane : Fin 3) (j : Nat) (h : 3 ≤ j) (h' : j < 10) :
    11 ≤ capLaneIds lane j ∧ capLaneIds lane j < 64 := by
  have e : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases capLaneCases lane with rfl|rfl|rfl <;>
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem capLaneRange (ids : Nat → Nat) (lane : Fin 3)
    (bound : ∀ j, 11 ≤ j → j < 64 → lo ≤ ids j ∧ ids j < hi) :
    ∀ j, 3 ≤ j → j < 10 → lo ≤ (ids ∘ capLaneIds lane) j ∧ (ids ∘ capLaneIds lane) j < hi :=
  fun j a b => let h := capLaneInternal lane j a b; bound _ h.1 h.2

theorem BoundedRipple.capLeft (p : BoundedRipple f lo hi prev xs out) :
    CapRipple f lo hi (prev 2) (xs.map fun p => ((p.1,true),(p.2.2,true))) (out 2) := by
  induction p with
  | nil => exact .nil
  | cons ids real bound _ ih =>
    exact .cons (ids ∘ capLaneIds 0) true (boundedRealizedCapLane ids 0 real)
      (capLaneRange ids 0 bound) ih

theorem BoundedRipple.capRight (p : BoundedRipple f lo hi prev xs out) :
    CapRipple f lo hi (prev 3) (xs.map fun p => ((p.2.1,true),(p.2.2,true))) (out 3) := by
  induction p with
  | nil => exact .nil
  | cons ids real bound _ ih =>
    exact .cons (ids ∘ capLaneIds 1) true (boundedRealizedCapLane ids 1 real)
      (capLaneRange ids 1 bound) ih

/-- A stand-alone compare word sharing the exact local cap-lane template
    used by the capped transition. The boundary proof can match it against
    either physical operand flag without inventing a flag equivalence. -/
theorem emitCapRipple (xs : List (Nat × Nat)) (seed : Fin base)
    (old : ∀ p ∈ xs, p.1 < base ∧ p.2 < base) (f : Cnf) :
    ∃ finish, ∃ p : Circuit base finish, ∃ last : Fin finish,
      finish = base+7*xs.length ∧
      CapRipple (p.output f) base finish seed.val
        (xs.map fun x => ((x.1,true),(x.2,true))) last.val := by
  induction xs generalizing base f with
  | nil => exact ⟨base,.stop,seed,by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := old x (List.mem_cons_self ..)
    let w : Wiring 3 base := fun i => if i.val = 0 then ⟨x.1,ha⟩ else if i.val = 1 then ⟨x.2,hb⟩ else seed
    let q := (capLane true).instantiate w
    have shape : q.finish = base+7 := by
      have h := (capLane true).instantiateSize w
      change q.finish+3 = base+10 at h
      omega
    let next := q.outputWires 9
    obtain ⟨finish,p,last,sz,tail⟩ := ih next (fun u hu => by
      obtain ⟨l,r⟩ := old u (List.mem_cons_of_mem _ hu)
      exact ⟨by omega,by omega⟩) (q.circuit.output f)
    refine ⟨finish,q.circuit.thenDo p,last,by simp only [List.length_cons,Nat.mul_succ]; omega,?_⟩
    rw [q.circuit.outputThen]
    have old0 : q.ids 0 = x.1 := (capLane true).instantiateOldOutput w 0 (by decide)
    have old1 : q.ids 1 = x.2 := (capLane true).instantiateOldOutput w 1 (by decide)
    have old2 : q.ids 2 = seed.val := (capLane true).instantiateOldOutput w 2 (by decide)
    have endId : q.ids 9 = next.val := rfl
    have rg (j : Nat) (a : 3 ≤ j) (b : j < 10) : base ≤ q.ids j ∧ q.ids j < finish := by
      unfold Instance.ids
      rw [dif_pos b]
      exact ⟨(capLane true).instantiateFreshOutput w ⟨j,b⟩ a,
        Nat.lt_of_lt_of_le (q.outputWires ⟨j,b⟩).isLt (by omega)⟩
    have tf := tail.retain (fun _ h => h) (by omega : base ≤ q.finish) (Nat.le_refl _)
    rw [← endId] at tf
    have both := CapRipple.cons q.ids true ((capLane true).instantiateRealized w f |>.mono (p.keep _)) rg tf
    simpa only [List.map_cons,old0,old1,old2] using both

end HittingXor.ER
