import HittingXor.CapTransport
import HittingXor.RegroupWiring
import HittingXor.ProjectionLinks
import HittingXor.CountConservation
namespace HittingXor.ER

/-- The capped adder's raw sum is negative, but its carry is positive.
    Its physical column is the ordinary full-adder core and the existing
    carry inversion, with no fabricated sum inversion. -/
def negSumAdder : Circuit 3 13 :=
  fullAdder.thenDo (.gate (11,false) (11,false) (by decide) (by decide) .stop)

def capAddLane (twice : Bool) (j : Nat) : Nat :=
  (if twice then [10,10,1,20,21,22,23,24,25,26,27,28,60]
    else [8,9,0,11,12,13,14,15,16,17,18,19,59])[j]?.getD 0

private theorem capAddRows (twice : Bool) :
    (negSumAdder.definitionRows (capAddLane twice)).all
      (fun c => (boundedColumn.definitionRows id).contains c) = true := by
  cases twice <;> decide

private theorem realizedSubtemplate (a : Circuit n k) (b : Circuit m h)
    (slots ids : Nat → Nat) (prior : b.Realized f ids)
    (inside : ∀ c ∈ a.definitionRows slots, c ∈ b.definitionRows id) :
    a.Realized f (ids ∘ slots) := by
  apply (a.realizedIffRows _ _).mpr
  intro c hc
  rw [Circuit.definitionRowsRename] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact (b.realizedIffRows _ _).mp prior _ (by
    rw [show ids = ids ∘ id by rfl,Circuit.definitionRowsRename]
    exact List.mem_map.mpr ⟨d,inside d hd,rfl⟩)

theorem boundedRealizedAddLane (ids : Nat → Nat) (twice : Bool)
    (real : boundedColumn.Realized f ids) :
    negSumAdder.Realized f (ids ∘ capAddLane twice) :=
  realizedSubtemplate _ _ _ _ real
    (fun _ h => by simpa using (List.all_eq_true.mp (capAddRows twice)) _ h)

def positiveAddLane (j : Nat) : Nat := if j = 12 then 13 else j

theorem positiveRealizedAddLane (ids : Nat → Nat) (real : posAdder.Realized f ids) :
    negSumAdder.Realized f (ids ∘ positiveAddLane) :=
  realizedSubtemplate _ _ _ _ real (by
    intro c hc
    have check : (negSumAdder.definitionRows positiveAddLane).all
      (fun row => (posAdder.definitionRows id).contains row) = true := by decide
    simpa using (List.all_eq_true.mp check) c hc)

theorem negSumAdderBits (v : Valuation) :
    (!(negSumAdder.evaluate v 8),negSumAdder.evaluate v 12) = addBit (v 0) (v 1) (v 2) := by
  rw [show negSumAdder = fullAdder.thenDo _ from rfl, Circuit.evaluateThen]
  have h := fullAdderBits v
  simp only [Circuit.evaluate,evaluateAnd,signedValue]
  cases a : v 0 <;> cases b : v 1 <;> cases c : v 2 <;> simp_all [addBit]


theorem GuardedLitEq.inversion (pin copy : Nat)
    (defn : ∀ c ∈ ext copy (pin,false) (pin,false), c ∈ f) :
    ∃ g, ∃ t : Trace f g, GuardedLitEq g [] (pin,false) (copy,true) ∧ t.cost ≤ 2 := by
  let target (b : Bool) := [Lit.phase (pin,false) (!b),Lit.phase (copy,true) b]
  have localCase (b : Bool) : ∃ g, ∃ t : Trace f g, target b ∈ g ∧ t.cost ≤ 1 := by
    cases b
    · have clause : [(copy,false),(pin,false)] ∈ f := defn _ (by simp [ext])
      exact ⟨_,.weak (b := target false) clause (by simp [target,Lit.phase,or_comm]) .nil,
        List.mem_cons_self ..,Nat.le_refl _⟩
    · have clause : [(copy,true),(pin,true),(pin,true)] ∈ f := defn _ (by simp [ext,flip])
      exact ⟨_,.weak (b := target true) clause (by simp [target,Lit.phase,or_comm]) .nil,
        List.mem_cons_self ..,Nat.le_refl _⟩
  obtain ⟨g,t,h,tc⟩ := deriveBatch f [target false,target true] 1 (by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact localCase false
    · exact localCase true)
  exact ⟨g,t,Or.inr (fun bit => by change target bit ∈ g; exact h _ (by cases bit <;> simp)),
    by simpa using tc⟩

theorem GuardedLitEq.trans (ab : GuardedLitEq f conds a b) (bc : GuardedLitEq f conds b c) :
    ∃ g, ∃ t : Trace f g, GuardedLitEq g conds a c ∧ t.cost ≤ 8 := by
  rcases ab with rfl|ab
  · exact ⟨f,.nil,bc,Nat.zero_le _⟩
  rcases bc with rfl|bc
  · exact ⟨f,.nil,Or.inr ab,Nat.zero_le _⟩
  let target (s : Bool) := conds ++ [Lit.phase a (!s),Lit.phase c s]
  have each (s : Bool) : ∃ g, ∃ t : Trace f g, target s ∈ g ∧ t.cost ≤ 4 := by
    let front := conds ++ [Lit.phase a (!s)]
    let after := conds ++ [Lit.phase c s]
    obtain ⟨var,polarity⟩ := b
    cases polarity <;> cases s
    · exact orientedResolve var _ _ front after (target false) (ab false) (bc false)
        (by simp [front,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [after,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,after,target,or_assoc,or_left_comm,or_comm])
    · exact orientedResolve var _ _ after front (target true) (bc true) (ab true)
        (by simp [after,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,after,target,or_assoc,or_left_comm,or_comm])
    · exact orientedResolve var _ _ after front (target false) (bc false) (ab false)
        (by simp [after,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,after,target,or_assoc,or_left_comm,or_comm])
    · exact orientedResolve var _ _ front after (target true) (ab true) (bc true)
        (by simp [front,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [after,Lit.phase,or_assoc,or_left_comm,or_comm])
        (by simp [front,after,target,or_assoc,or_left_comm,or_comm])
  obtain ⟨g,t,h,tc⟩ := deriveBatch f [target false,target true] 4 (by
    intro s m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact each false
    · exact each true)
  exact ⟨g,t,Or.inr (fun bit => by change target bit ∈ g; exact h _ (by cases bit <;> simp)),
    by simpa using tc⟩


inductive NegativeSumRipple (f : Cnf) : Nat → List (Nat × Nat) → List Lit → Nat → Prop
  | nil : NegativeSumRipple f carry [] [] carry
  | cons (ids : Nat → Nat) : negSumAdder.Realized f ids →
      NegativeSumRipple f (ids 12) rest sums last →
      NegativeSumRipple f (ids 2) ((ids 0,ids 1)::rest) ((ids 8,false)::sums) last

theorem NegativeSumRipple.keep (d : NegativeSumRipple f carry xs sums last)
    (t : Trace f g) : NegativeSumRipple g carry xs sums last := by
  induction d with
  | nil => exact .nil
  | cons ids defn _ ih => exact .cons ids (defn.mono t.keep) ih

/-- Attach both arithmetic ripples to the sum comparator. Its operand
    literals are the actual complemented outputs of those ripples. -/
theorem BoundedRipple.capSumAdders (p : BoundedRipple f lo hi seed xs out) :
    ∃ as bs,
      NegativeSumRipple f (seed 0) (xs.map fun x => (x.1,x.2.1)) as (out 0) ∧
      NegativeSumRipple f (seed 1) (xs.map fun x => (x.2.2,x.2.2)) bs (out 1) ∧
      CapRipple f lo hi (seed 4) (as.zip bs) (out 4) := by
  induction p with
  | nil => exact ⟨[],[],.nil,.nil,.nil⟩
  | cons ids defs space _ ih =>
    obtain ⟨a,b,ar,br,cr⟩ := ih
    exact ⟨(ids 16,false)::a,(ids 25,false)::b,
      .cons (ids ∘ capAddLane false) (boundedRealizedAddLane ids false defs) ar,
      .cons (ids ∘ capAddLane true) (boundedRealizedAddLane ids true defs) br,
      .cons (ids ∘ capLaneIds 2) false (boundedRealizedCapLane ids 2 defs)
        (fun j a b => let h := capLaneInternal 2 j a b; space _ h.1 h.2) cr⟩

theorem guardedNegatives (h : GuardedWireEq f conds a b) :
    GuardedLitEq f conds (a,false) (b,false) := by
  simpa [Lit.phase] using (GuardedLitEq.fromWire h).polar false

private theorem posAdderInversion (ids : Nat → Nat) (real : posAdder.Realized f ids) :
    ∀ c ∈ ext (ids 12) (ids 8,false) (ids 8,false), c ∈ f := by
  intro c h
  apply (posAdder.realizedIffRows _ _).mp real
  simp only [posAdder,fullAdder,Circuit.thenDo,Circuit.definitionRows]
  simp only [List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))

/-- Equality on actual sum wires, with one side's literal negative and the
    other positive. Reuse the two existing adder cores and the ordinary
    ripple's genuine sum inversion. -/
theorem NegativeSumRipple.alignPositive
    (p : NegativeSumRipple f ca xs outA la)
    (q : RealizedRipple f cb xs outB lb) (carry : GuardedWireEq f [] ca cb) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (fun a b => GuardedLitEq g [] a (b,true)) outA outB ∧
      GuardedWireEq g [] la lb ∧ t.cost ≤ 3860*xs.length := by
  cases p with
  | nil =>
    cases q
    exact ⟨f,.nil,.nil,carry,by simp [Trace.cost]⟩
  | cons lid ldefs next =>
    cases q with
    | cons rid rdefs eqA eqB eqC tail =>
      let right := rid ∘ positiveAddLane
      have same (j : Nat) (h : j < 3) : GuardedWireEq f [] (lid j) (right j) := by
        have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases e with rfl|rfl|rfl
        · exact Or.inl eqA.symm
        · exact Or.inl eqB.symm
        · simpa [right,positiveAddLane] using eqC.symm ▸ carry
      obtain ⟨mid,t,agree,tc⟩ := negSumAdder.existingCongruence lid right []
        ldefs (positiveRealizedAddLane rid rdefs) (by simp) (fun _ => false) (by simp) same
      have s : GuardedLitEq mid [] (lid 8,false) (rid 8,false) := guardedNegatives (agree 8 (by decide))
      obtain ⟨middle,u,invert,uc⟩ := GuardedLitEq.inversion (rid 8) (rid 12)
        (fun c hc => t.keep _ (posAdderInversion rid rdefs c hc))
      obtain ⟨ready,v,eq,vc⟩ := (s.keep u).trans invert
      let front := t.thenDo (u.thenDo v)
      have linked : GuardedWireEq ready [] (lid 12) (rid 13) := ((agree 12 (by decide)).keep u).keep v
      obtain ⟨g,w,more,last,wc⟩ := NegativeSumRipple.alignPositive
        (next.keep front) (tail.mono front.keep) linked
      refine ⟨g,front.thenDo w,.cons (eq.keep w) more,last,?_⟩
      simp only [front,Trace.costThen,List.length_cons,Nat.mul_succ]
      change t.cost ≤ 3850 at tc
      omega
termination_by xs.length
decreasing_by simp_wf; subst_vars; simp

theorem alignSignedParent (a : AlignedWires (fun l r => GuardedLitEq f [] l (r,true)) xs zs)
    (b : AlignedWires (GuardedWireEq f []) ys zs) :
    ∃ g, ∃ t : Trace f g, AlignedWires (fun l r => GuardedLitEq g [] l (r,true)) xs ys ∧
      t.cost ≤ 10*xs.length := by
  induction a generalizing ys with
  | nil =>
    cases b
    exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons x z xs zs eq _ ih =>
    cases b with
    | @cons y _ ys _ wp rest =>
      obtain ⟨mid,r,e,rc⟩ := guardedEqSymm [] y z wp
      obtain ⟨mid',s,first,sc⟩ := (eq.keep r).trans (GuardedLitEq.fromWire e)
      let front := r.thenDo s
      obtain ⟨_,u,all,uc⟩ := ih rest
      obtain ⟨g,t,inc,tc⟩ := u.rebase mid' front.keep
      refine ⟨g,front.thenDo t,.cons (first.keep t) ?_,?_⟩
      · exact all.mono (fun _ _ h => h.imp_right (fun h b => inc _ (h b)))
      · simp only [front,Trace.costThen,tc,List.length_cons,Nat.mul_succ]; omega

/-- The sum comparator's physical input bits are exactly the conserved
    parent count, expressed as signed equalities. The other bits remain
    tied to the actual doubling ripple for the one-hot cap. -/
theorem BoundedRipple.alignParentSum (p : BoundedRipple f lo hi seed xs out)
    (sums : SplitCount base w) (conservation : sums.Witness f (seed 0))
    (used : xs.map (fun x => (x.1,x.2.1)) = sums.left.raw.zip sums.right.raw) :
    ∃ a b g, ∃ t : Trace f g,
      CapRipple g lo hi (seed 4) (a.zip b) (out 4) ∧
      NegativeSumRipple g (seed 1) (xs.map fun x => (x.2.2,x.2.2)) b (out 1) ∧
      AlignedWires (fun l r => GuardedLitEq g [] l (r,true)) a sums.parent.raw ∧
      t.cost ≤ 3870*xs.length := by
  obtain ⟨a,b,l,r,comp⟩ := p.capSumAdders
  have positive := conservation.1
  rw [← used] at positive
  obtain ⟨g,t,ab,_,tc⟩ := l.alignPositive positive (Or.inl rfl)
  obtain ⟨g',u,units,uc⟩ := alignSignedParent ab
    (conservation.2.mono (fun _ _ h => h.keep t))
  have len : a.length = xs.length := by
    change a.length = xs.length
    have s : ∀ l : List (Nat × Nat), ∀ a : List Lit, ∀ c d,
        NegativeSumRipple f c l a d → a.length = l.length := by
      intro l a c d h
      induction h <;> simp_all
    rw [s _ _ _ _ l,List.length_map]
  simp only [List.length_map] at tc
  let tr := t.thenDo u
  refine ⟨a,b,g',tr,comp.retain tr.keep (Nat.le_refl _) (Nat.le_refl _),r.keep tr,units,?_⟩
  simp only [tr,Trace.costThen]
  rw [len] at uc
  omega

end HittingXor.ER
