import HittingXor.RupResolution

namespace HittingXor.ER

def Reason.embed (r : Reason f c us out)
    (inc : ∀ d ∈ f, d ∈ g) : Reason g c us out :=
  ⟨r.blockers, inc _ r.source, r.blocked⟩

def Trail.embed (p : Trail f c us) (inc : ∀ d ∈ f, d ∈ g) : Trail g c us :=
  match p with
  | .empty => .empty
  | .push q r => .push (q.embed inc) (r.embed inc)

theorem Trail.embedWork (p : Trail f c us) (inc : ∀ d ∈ f, d ∈ g) :
    (p.embed inc).work = p.work := by
  induction p with
  | empty => rfl
  | push _ _ ih => simp [embed, work, ih, Reason.embed]

/-- A local truth-table cut, whose leaves are explicit RUP witnesses. -/
inductive Cut (f : Cnf) : Clause → Type
  | leaf {c us} : Trail f c us → Reason f c us [] → Cut f c
  | split {c} (v : Nat) :
      Cut f ((v,true) :: c) → Cut f ((v,false) :: c) → Cut f c

def Cut.budget : Cut f c → Nat
  | .leaf t r => t.work + 3*r.blockers.length + 1
  | .split _ hi lo => hi.budget + lo.budget + 2

def Cut.within : Cut f c → Nat → Nat → Prop
  | .leaf t r, _, perLeaf => t.work + 3*r.blockers.length + 1 ≤ perLeaf
  | .split _ _ _, 0, _ => False
  | .split _ hi lo, d+1, perLeaf => hi.within d perLeaf ∧ lo.within d perLeaf

private theorem twoPositive (d : Nat) : 1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

/-- Cost of a depth-d cut: the branching is only over its explicit local inputs. -/
theorem Cut.budgetBound (p : Cut f c) (d perLeaf : Nat) (h : p.within d perLeaf) :
    p.budget + 2 ≤ (perLeaf + 2) * 2^d := by
  induction p generalizing d with
  | leaf t r =>
    have hr : t.work + 3*r.blockers.length + 1 ≤ perLeaf := h
    have hb := twoPositive d
    have hm := Nat.mul_le_mul_left (perLeaf+2) hb
    simp only [Cut.budget]
    omega
  | split v hi lo ih il =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      obtain ⟨hh, hl⟩ := h
      have h0 := ih d hh
      have h1 := il d hl
      simp only [Cut.budget, Nat.pow_succ, Nat.mul_assoc, Nat.mul_two, Nat.mul_add]
      omega

private theorem Cut.buildIn (p : Cut f c) (base : Cnf)
    (inc : ∀ d ∈ f, d ∈ base) :
    ∃ g, ∃ t : Trace base g, c ∈ g ∧ t.cost ≤ p.budget := by
  induction p generalizing base with
  | leaf p r =>
    obtain ⟨g,t,h,hs⟩ := rupResolution (p.embed inc) (r.embed inc)
    refine ⟨g,t,h,?_⟩
    simpa [Cut.budget, Trail.embedWork, Reason.embed] using hs
  | @split c v hi lo ih il =>
    obtain ⟨g,t,hm,ht⟩ := ih base inc
    obtain ⟨g',t',hn,ht'⟩ := il g (fun d hd => t.keep d (inc d hd))
    have hp := t'.keep _ hm
    let close : Trace g' (c :: (c ++ c) :: g') :=
      .res (s := true) hp hn (Trace.weak (a := c ++ c) (b := c) (by simp [resolvent]) (by
        intro d hd
        simpa using hd) .nil)
    refine ⟨_, t.thenDo (t'.thenDo close), by simp, ?_⟩
    rw [Trace.costThen, Trace.costThen]
    have htwo : close.cost = 2 := rfl
    simp only [Cut.budget]
    omega

/-- The local cut is translated to pure syntax, preserving its explicit bound. -/
theorem Cut.build (p : Cut f c) (d perLeaf : Nat) (h : p.within d perLeaf) :
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost + 2 ≤ (perLeaf + 2) * 2^d := by
  obtain ⟨g,t,hm,ht⟩ := p.buildIn f (fun _ hd => hd)
  have hb := p.budgetBound d perLeaf h
  exact ⟨g,t,hm,by omega⟩

end HittingXor.ER
