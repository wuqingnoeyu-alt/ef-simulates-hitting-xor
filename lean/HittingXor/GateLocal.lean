import HittingXor.LocalCut

namespace HittingXor.ER

theorem flipFlip (l : Lit) : flip (flip l) = l := by
  cases l with
  | mk v s => cases s <;> rfl

/-- A literal forced by the negation of the target or the current unit trail. -/
def forcedOn (target trail : Clause) (l : Lit) : Prop :=
  flip l ∈ target ∨ l ∈ trail

/-- RUP witnesses for the two input-directing cases of an AND definition.
    Each uses an actual source gate clause and at most two blockers. -/
def andTrue (v : Nat) (a b : Lit)
    (src : [(v,true), flip a, flip b] ∈ f)
    (ha : forcedOn c us a) (hb : forcedOn c us b) :
    Reason f c us [(v,true)] :=
  ⟨[flip a,flip b],src,by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [flipFlip] using ha
    · simpa [flipFlip] using hb⟩

def andFalse (v : Nat) (a : Lit)
    (src : [(v,false), a] ∈ f)
    (ha : forcedOn c us (flip a)) :
    Reason f c us [(v,false)] :=
  ⟨[a],src,by
    intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    simpa [forcedOn, flipFlip] using ha⟩

/-- Turn a reason into the final conflict if its output is denied by the goal. -/
def Reason.denied (r : Reason f c us [l]) (h : l ∈ c) : Reason f c us [] :=
  ⟨l :: r.blockers,r.source,by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Or.inl h
    · exact r.blocked x hm⟩

/-- With a supplied chronological sequence of gate evaluations, each rule adds
    at most two blockers. This is a bound on the witness-to-kernel bridge,
    independent of the formula's total number of variables. -/
inductive GateEvaluations (f : Cnf) (target : Clause) : Clause → Type
  | empty : GateEvaluations f target []
  | push {us u} : GateEvaluations f target us →
      (reason : Reason f target us [u]) →
      reason.blockers.length ≤ 2 → GateEvaluations f target (u :: us)

def GateEvaluations.trail : GateEvaluations f c us → Trail f c us
  | .empty => .empty
  | .push earlier r _ => .push earlier.trail r

theorem GateEvaluations.linearBudget (g : GateEvaluations f c us) :
    g.trail.work ≤ 7 * us.length := by
  induction g with
  | empty => exact Nat.le_refl _
  | push _ _ b ih =>
    simp only [trail, Trail.work, List.length_cons]
    omega

end HittingXor.ER
