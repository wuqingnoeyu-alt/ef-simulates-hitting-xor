import HittingXor.ParityJoin

namespace HittingXor.ER

/-- Each addition has explicit input, term and output wires. Equality
    connects the previous output to this input even when the IDs differ. -/
structure AffineLink where
  input : Nat
  term : Nat
  output : Nat
  deriving DecidableEq

def AffineLink.zeroRow (l : AffineLink) : Clause :=
  [(l.output,false),(l.input,true),(l.term,true)]

/-- These are concrete clauses consumed by the trace, not semantic claims
    of equivalence. The preceding output ID is fixed recursively. -/
def LinkedRows (f : Cnf) (guards : Clause) (start : Nat) : List AffineLink → Prop
  | [] => True
  | l :: rest =>
    EqIn f start l.input ∧ (l.term,false) :: guards ∈ f ∧
      l.zeroRow ∈ f ∧ LinkedRows f guards l.output rest

def linkedOutput (start : Nat) : List AffineLink → Nat
  | [] => start
  | l :: rest => linkedOutput l.output rest

theorem LinkedRows.mono (inc : ∀ c ∈ f, c ∈ g) (start : Nat)
    (ls : List AffineLink) (h : LinkedRows f guards start ls) :
    LinkedRows g guards start ls := by
  induction ls generalizing start with
  | nil => trivial
  | cons l rest ih =>
    obtain ⟨eq,term,row,tail⟩ := h
    exact ⟨fun bit => inc _ (eq bit),inc _ term,inc _ row,ih _ tail⟩

/-- Splice any number of actual local row derivations. Each step refers
    to the preceding guarded output by membership, without re-emitting its
    proof. One resolution transports it and one local chain adds the term. -/
theorem propagateLinkedRows (guards : Clause) (start : Nat) (ls : List AffineLink)
    (init : (start,false) :: guards ∈ f)
    (links : LinkedRows f guards start ls) :
    ∃ g, ∃ t : Trace f g, (linkedOutput start ls,false) :: guards ∈ g ∧
      t.cost ≤ ls.length * (6*guards.length+13) := by
  induction ls generalizing f start with
  | nil => exact ⟨f,.nil,init,by simp [Trace.cost]⟩
  | cons l rest ih =>
    obtain ⟨eq,term,row,remaining⟩ := links
    let pass := transportGuardedZero guards start l.input eq init
    obtain ⟨mid,t,hz,hc⟩ := guardedXorZero guards l.input l.term l.output
      (List.mem_cons_self ..) (pass.keep _ term) (pass.keep _ row)
    let pre := pass.thenDo t
    obtain ⟨out,u,hm,uc⟩ := ih l.output hz
      (remaining.mono pre.keep l.output rest)
    refine ⟨out,pre.thenDo u,hm,?_⟩
    rw [Trace.costThen,show pre.cost = 1+t.cost from by rw [Trace.costThen]; rfl,
      List.length_cons,Nat.add_mul]
    omega

/-- Disjointness use: a proved unit for the normalized contradiction closes
    the entire guarded chain, using one final resolution. -/
theorem closeLinkedConflict (guards : Clause) (start : Nat) (ls : List AffineLink)
    (init : (start,false) :: guards ∈ f) (links : LinkedRows f guards start ls)
    (unit : [(linkedOutput start ls,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, guards ∈ g ∧
      t.cost ≤ ls.length * (6*guards.length+13)+1 := by
  obtain ⟨mid,t,h,ht⟩ := propagateLinkedRows guards start ls init links
  let close : Trace mid (guards::mid) := .res (s := true) (t.keep _ unit) h .nil
  exact ⟨guards::mid,t.thenDo close,List.mem_cons_self ..,by
    rw [Trace.costThen]
    change t.cost+1 ≤ _
    omega⟩

/-- Entailment use: point the last result at a separately allocated target
    violation wire using its proved equality, not by rewriting its ID. -/
theorem closeLinkedEntailment (guards : Clause) (start target : Nat) (ls : List AffineLink)
    (init : (start,false) :: guards ∈ f) (links : LinkedRows f guards start ls)
    (targetEq : EqIn f (linkedOutput start ls) target) :
    ∃ g, ∃ t : Trace f g, (target,false) :: guards ∈ g ∧
      t.cost ≤ ls.length * (6*guards.length+13)+1 := by
  obtain ⟨mid,t,h,ht⟩ := propagateLinkedRows guards start ls init links
  let close := transportGuardedZero guards (linkedOutput start ls) target
    (fun bit => t.keep _ (targetEq bit)) h
  exact ⟨_,t.thenDo close,List.mem_cons_self ..,by
    rw [Trace.costThen]
    change t.cost+1 ≤ _
    omega⟩

/-- A regression with three separately allocated accumulator inputs.
    A mismatched link is rejected before it can be used by the assembler. -/
private def threeLinks : List AffineLink := [⟨1,2,3⟩,⟨4,5,6⟩,⟨7,8,9⟩]
private def threeGuards : Clause := [(10,false),(11,false)]
private def threeInput : Cnf :=
  ([(0,false) :: threeGuards,[(9,true)]]
    ++ ([(0,1),(3,4),(6,7)].flatMap fun (a,b) => [equalClause a b false,equalClause a b true])
    ++ (threeLinks.flatMap fun l => [(l.term,false) :: threeGuards,l.zeroRow]))

example : ∃ g, ∃ t : Trace threeInput g, threeGuards ∈ g ∧ t.cost ≤ 76 := by
  have eq (sign : Bool) (a b : Nat)
      (h : (a,b) ∈ ([(0,1),(3,4),(6,7)] : List (Nat × Nat))) :
      equalClause a b sign ∈ threeInput := by
    unfold threeInput
    apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    exact ⟨(a,b),h,by cases sign <;> simp⟩
  have links : LinkedRows threeInput threeGuards 0 threeLinks :=
    ⟨fun b => eq b 0 1 (by decide),by decide,by decide,
      fun b => eq b 3 4 (by decide),by decide,by decide,
      fun b => eq b 6 7 (by decide),by decide,by decide,True.intro⟩
  exact closeLinkedConflict threeGuards 0 threeLinks (by decide) links (by decide)

example : ¬ LinkedRows threeInput threeGuards 0 [⟨1,2,3⟩,⟨7,8,9⟩] := by
  intro h
  have wrong := h.2.2.2.1 true
  exact (by decide : equalClause 3 7 true ∉ threeInput) wrong

end HittingXor.ER
