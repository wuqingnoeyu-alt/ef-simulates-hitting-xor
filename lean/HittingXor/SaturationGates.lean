import HittingXor.BoundedGates

namespace HittingXor.ER

private theorem traceCostCast {g h : Cnf} (e : g = h) (t : Trace f g) :
    (e ▸ t : Trace f h).cost = t.cost := by cases e; rfl

/-- Resolve a leading list of known false literals away, without
    re-emitting any of the clauses that supplied the units. -/
theorem stripUnitPrefix (front tail : Clause) (premise : front ++ tail ∈ f)
    (units : ∀ l ∈ front, [flip l] ∈ f) :
    ∃ g, ∃ t : Trace f g, tail ∈ g ∧ t.cost ≤ front.length := by
  induction front generalizing f with
  | nil => exact ⟨f,.nil,premise,Nat.le_refl _⟩
  | cons l rest ih =>
    obtain ⟨v,s⟩ := l
    let result := rest ++ tail
    have head : (v,s) :: result ∈ f := premise
    have hu : (v,!s) :: [] ∈ f := units _ (List.mem_cons_self ..)
    have hr : resolvent s result [] = result := by cases s <;> simp [resolvent]
    let one : Trace f (result :: f) := congrArg (· :: f) hr ▸ .res head hu .nil
    have oneCost : one.cost = 1 := by
      dsimp only [one]
      rw [traceCostCast]
      rfl
    obtain ⟨g,t,hm,ht⟩ := ih (f := result :: f) (List.mem_cons_self ..)
      (fun l hl => List.mem_cons_of_mem _ (units l (List.mem_cons_of_mem _ hl)))
    refine ⟨g,one.thenDo t,hm,?_⟩
    rw [Trace.costThen,oneCost]
    simp only [List.length_cons]
    omega

/-- The highest bound bit is clear in the constant width chosen for
    prefix counts. Resolve that original unit with the doubled-bound
    carry link, rather than treating no-wrap as a separate assumption. -/
theorem emitCapNoWrap (high carry : Nat) (msb : [(high,false)] ∈ f)
    (link : [(high,true),(carry,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(carry,false)] ∈ g ∧ t.cost ≤ 1 := by
  let t : Trace f ([(carry,false)] :: f) := .res (s := true) link msb .nil
  exact ⟨_,t,List.mem_cons_self ..,Nat.le_refl _⟩

/-- Transport the parent below-cap unit through the actual comparator
    equality. The no-wrap premise is the doubled cap's clear carry. -/
theorem emitParentBelow (w : Fin 8 -> Nat) (parent : Nat)
    (links : [(w 1,true),(w 2,false),(w 3,false),(w 4,true)] ∈ f)
    (nw : [(w 1,false)] ∈ f) (left : [(w 2,true)] ∈ f) (right : [(w 3,true)] ∈ f)
    (eq : [(w 4,false),(parent,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(parent,true)] ∈ g ∧ t.cost ≤ 4 := by
  let pre : Clause := [(w 1,true),(w 2,false),(w 3,false)]
  have hpre : ∀ l ∈ pre, [flip l] ∈ f := by
    intro l hl
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  obtain ⟨g,t,hm,sz⟩ := stripUnitPrefix pre [(w 4,true)] links hpre
  let r : Trace g ([(parent,true)] :: g) := .res (s := true) hm (t.keep _ eq) .nil
  refine ⟨_,t.thenDo r,List.mem_cons_self ..,?_⟩
  rw [Trace.costThen]
  change t.cost + 1 ≤ 4
  change t.cost ≤ 3 at sz
  omega

/-- Use the same actual word links for the root-to-child saturation step.
    The parent equality to twice the child cap is expressed by the
    sum-equality unit after it is transported to this circuit. -/
theorem emitChildSaturation (w : Fin 8 -> Nat)
    (linksL : [(w 1,true),(w 2,false),(w 3,false),(w 5,false),(w 6,true)] ∈ f)
    (linksR : [(w 1,true),(w 2,false),(w 3,false),(w 5,false),(w 7,true)] ∈ f)
    (nw : [(w 1,false)] ∈ f) (left : [(w 2,true)] ∈ f) (right : [(w 3,true)] ∈ f)
    (same : [(w 5,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(w 6,true)] ∈ g ∧ [(w 7,true)] ∈ g ∧ t.cost ≤ 8 := by
  let pre : Clause := [(w 1,true),(w 2,false),(w 3,false),(w 5,false)]
  have hpre : ∀ l ∈ pre, [flip l] ∈ f := by
    intro l hl
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨g,t,hm,sz⟩ := stripUnitPrefix pre [(w 6,true)] linksL hpre
  obtain ⟨h,u,hn,su⟩ := stripUnitPrefix pre [(w 7,true)] (t.keep _ linksR)
    (fun l hl => t.keep _ (hpre l hl))
  refine ⟨h,t.thenDo u,u.keep _ hm,hn,?_⟩
  rw [Trace.costThen]
  change t.cost ≤ 4 at sz
  change u.cost ≤ 4 at su
  omega

set_option maxRecDepth 2048 in
/-- The no-wrap unit uses the same carry ID as the emitted bounded
    clauses, and the original constant-zero clause stays in the arena. -/
theorem clearTopCarryRegression :
    let f : Cnf := [[(0,true)],[(1,false)]]
    ∃ g, ∃ out : Emission f g, ∃ carry,
      [(1,true),(carry,false)] ∈ g ∧ [(carry,false)] ∈ g ∧ out.cost ≤ 213407020 := by
  dsimp only
  let f : Cnf := [[(0,true)],[(1,false)]]
  let xs : List (Nat × Nat × Nat) := [(2,3,1)]
  have hf : Bounded 4 f := by
    intro c hc l hl
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> rw [List.mem_singleton.mp hl] <;> decide
  have ht : [(0,true)] ∈ f := List.mem_cons_self ..
  have hz : [(1,false)] ∈ f := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have input : ∀ x ∈ xs, x.1 < 4 ∧ x.2.1 < 4 ∧ x.2.2 < 4 := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    decide
  obtain ⟨_,_,last,_,_,g,p,_,_,_,_,_,link,cost⟩ := emitBoundedWords xs (by simp [xs])
    input hf (0 : Fin 4) (1 : Fin 4) ht hz
  have bit := link 1 (by decide)
  obtain ⟨g',u,clear,price⟩ := emitCapNoWrap 1 (last 1).val (p.keep _ hz) bit
  refine ⟨g',p.append (.batch u .nil),(last 1).val,u.keep _ bit,clear,?_⟩
  rw [Emission.costAppend]
  simp only [Emission.cost,Nat.add_zero]
  simp only [xs,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] at cost
  omega

end HittingXor.ER
