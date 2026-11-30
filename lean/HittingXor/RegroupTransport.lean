import HittingXor.RegroupWiring
import HittingXor.ProjectionLinks

namespace HittingXor.ER
attribute [local irreducible] posAdder regroupColumn

theorem AlignedWires.zip {A : α → β → Prop} {B : γ → δ → Prop}
    (x : AlignedWires A as bs) (y : AlignedWires B cs ds) :
    AlignedWires (fun (l : α × γ) (r : β × δ) => A l.1 r.1 ∧ B l.2 r.2)
      (as.zip cs) (bs.zip ds) := by
  induction x generalizing cs ds with
  | nil => exact .nil
  | cons hx _ ih =>
    cases y with
    | nil =>
      exact .nil
    | cons hy hr => exact .cons ⟨hx,hy⟩ (ih hr)

theorem RealizedRipple.outputLength (p : RealizedRipple f carry xs out last) :
    out.length = xs.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]

/-- Compose two physical equalities by resolving their shared wire,
    including when one pair aliases the exact same ID. -/
theorem transWireEq (a b c : Nat)
    (ab : GuardedWireEq f [] a b) (bc : GuardedWireEq f [] b c) :
    ∃ g, ∃ t : Trace f g, GuardedWireEq g [] a c ∧ t.cost ≤ 8 := by
  cases ab with
  | inl eq => exact ⟨f,.nil,eq ▸ bc,by simp [Trace.cost]⟩
  | inr l =>
    cases bc with
    | inl eq => exact ⟨f,.nil,eq ▸ Or.inr l,by simp [Trace.cost]⟩
    | inr r =>
      have prove (bit : Bool) : ∃ g, ∃ t : Trace f g,
          [(a,!bit),(c,bit)] ∈ g ∧ t.cost ≤ 4 := by
        cases bit
        · exact orientedResolve b _ _ [(c,false)] [(a,true)] [(a,true),(c,false)]
            (r false) (l false) (by simp) (by simp [or_comm]) (by simp [or_comm])
        · exact orientedResolve b _ _ [(a,false)] [(c,true)] [(a,false),(c,true)]
            (l true) (r true) (by simp [or_comm]) (by simp) (by simp)
      obtain ⟨g,t,h0,tc⟩ := prove false
      obtain ⟨_,u,h1,uc⟩ := prove true
      obtain ⟨out,z,keep,zc⟩ := u.rebase g t.keep
      refine ⟨out,t.thenDo z,.inr ?_,?_⟩
      · intro b
        cases b
        · exact z.keep _ h0
        · exact keep _ h1
      · rw [Trace.costThen,zc]
        omega

theorem emitAlignedTrans (p : AlignedWires (GuardedWireEq f []) xs ys)
    (q : AlignedWires (GuardedWireEq f []) ys zs) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) xs zs ∧ t.cost ≤ 8*xs.length := by
  cases p with
  | nil =>
    cases q
    exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons a b aa bb left tail =>
    cases q with
    | @cons _ c _ cc right tail' =>
      obtain ⟨mid,t,ab,tc⟩ := transWireEq a b c left right
      obtain ⟨out,u,done,uc⟩ := emitAlignedTrans (tail.mono (fun _ _ e => e.keep t))
        (tail'.mono (fun _ _ e => e.keep t))
      refine ⟨out,t.thenDo u,.cons (ab.keep u) done,?_⟩
      rw [Trace.costThen]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
termination_by xs.length

theorem emitAlignedFlip (p : AlignedWires (GuardedWireEq f []) xs ys) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) ys xs ∧ t.cost ≤ 2*xs.length := by
  cases p with
  | nil => exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons a b aa bb h tail =>
    obtain ⟨mid,t,rel,tc⟩ := guardedEqSymm [] a b h
    obtain ⟨out,u,done,uc⟩ := emitAlignedFlip (tail.mono (fun _ _ e => e.keep t))
    refine ⟨out,t.thenDo u,.cons (rel.keep u) done,?_⟩
    rw [Trace.costThen]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
termination_by xs.length

theorem alignedFromPairs (xs ys : List Nat) (len : xs.length = ys.length)
    (proof : ∀ p ∈ xs.zip ys,
      [(p.1,false),(p.2,true)] ∈ f ∧ [(p.1,true),(p.2,false)] ∈ f) :
    AlignedWires (GuardedWireEq f []) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; exact .nil
  | cons a aa ih =>
    cases ys with
    | nil => simp at len
    | cons b bb =>
      have eq := proof (a,b) (by simp)
      refine .cons (.inr (fun bit => ?_)) (ih bb (by simpa using len) ?_)
      · cases bit
        · exact eq.2
        · exact eq.1
      · intro p hp
        exact proof p (List.mem_cons_of_mem _ hp)

theorem regroupWidth {f : Cnf} (raw : List (Fin 4 → Nat))
    (start : Fin 6 → Nat) (sums : Fin 6 → List Nat) (ends : Fin 6 → Nat)
    (native : ∀ i, RealizedRipple f (start i) (regroupOperands raw sums i) (sums i) (ends i)) :
    (sums 0).length = raw.length ∧ (sums 1).length = raw.length ∧
    (sums 2).length = raw.length ∧ (sums 3).length = raw.length ∧
    (sums 4).length = raw.length ∧ (sums 5).length = raw.length := by
  have a := (native 0).outputLength
  have b := (native 1).outputLength
  have c := (native 2).outputLength
  have d := (native 3).outputLength
  have e := (native 4).outputLength
  have g := (native 5).outputLength
  change (sums 0).length = (raw.map _).length at a
  change (sums 1).length = (raw.map _).length at b
  change (sums 3).length = (raw.map _).length at d
  change (sums 4).length = (raw.map _).length at e
  simp only [List.length_map] at a b d e
  change (sums 2).length = ((sums 0).zip (sums 1)).length at c
  change (sums 5).length = ((sums 3).zip (sums 4)).length at g
  rw [List.length_zip,a,b,Nat.min_self] at c
  rw [List.length_zip,d,e,Nat.min_self] at g
  exact ⟨a,b,c,d,e,g⟩

def samePair (f : Cnf) (x y : Nat × Nat) : Prop :=
  GuardedWireEq f [] x.1 y.1 ∧ GuardedWireEq f [] x.2 y.2

theorem alignSamePair (f : Cnf) (xs : List (Nat × Nat)) :
    AlignedWires (samePair f) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨.inl rfl,.inl rfl⟩ ih

private theorem samePair.keep (h : samePair f a b) (t : Trace f g) : samePair g a b :=
  ⟨h.1.keep t,h.2.keep t⟩

theorem compareRippleTree (seed : Nat)
    (a1 : RealizedRipple f seed x1 u1 endA) (b1 : RealizedRipple f seed y1 v1 endB)
    (a2 : RealizedRipple f seed x2 u2 endC) (b2 : RealizedRipple f seed y2 v2 endD)
    (a3 : RealizedRipple f seed (u1.zip u2) u3 endE)
    (b3 : RealizedRipple f seed (v1.zip v2) v3 endF)
    (h1 : AlignedWires (samePair f) x1 y1) (h2 : AlignedWires (samePair f) x2 y2) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) u3 v3 ∧
      t.cost ≤ 4235*(x1.length+x2.length+(u1.zip u2).length) := by
  obtain ⟨m1,t1,p1,_,c1⟩ := RealizedRipple.congruence a1 b1 (.inl rfl) h1
  obtain ⟨m2,t2,p2,_,c2⟩ := RealizedRipple.congruence (a2.mono t1.keep) (b2.mono t1.keep)
    (.inl rfl) (h2.mono (fun _ _ h => h.keep t1))
  let before : Trace f m2 := t1.thenDo t2
  have done1 : AlignedWires (GuardedWireEq m2 []) u1 v1 :=
    p1.mono (fun _ _ h => h.keep t2)
  have inputs : AlignedWires (samePair m2) (u1.zip u2) (v1.zip v2) := done1.zip p2
  obtain ⟨g,tail,res,_,tc⟩ := RealizedRipple.congruence (a3.mono before.keep) (b3.mono before.keep)
    (.inl rfl) inputs
  refine ⟨g,before.thenDo tail,res,?_⟩
  simp only [before,Trace.costThen,Nat.mul_add]
  omega

theorem glueRegroupEq (a : AlignedWires (GuardedWireEq f []) xs midA)
    (b : AlignedWires (GuardedWireEq f []) midA midB)
    (c : AlignedWires (GuardedWireEq f []) ys midB) :
    ∃ g, ∃ t : Trace f g, AlignedWires (GuardedWireEq g []) xs ys ∧
      t.cost ≤ 16*xs.length+2*ys.length := by
  obtain ⟨p,atA,d,dc⟩ := emitAlignedTrans a b
  obtain ⟨q,rev,other,oc⟩ := emitAlignedFlip (c.mono (fun _ _ h => h.keep atA))
  obtain ⟨final,u,h,hc⟩ := emitAlignedTrans (d.mono (fun _ _ h => h.keep rev)) other
  exact ⟨final,atA.thenDo (rev.thenDo u),h,by simp only [Trace.costThen]; omega⟩

end HittingXor.ER
