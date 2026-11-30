import HittingXor.RupResolution

namespace HittingXor.ER

def terminal (start : Nat) : List Nat → Nat
  | [] => start
  | a :: rest => terminal a rest

def upperEdges (start : Nat) : List Nat → Cnf
  | [] => []
  | a :: rest => [(a,true),(start,false)] :: upperEdges a rest

def lowerEdges (start : Nat) : List Nat → Cnf
  | [] => []
  | a :: rest => [(start,false),(a,true)] :: lowerEdges a rest

/-- The syntactic descent on one already selected chain. The encoded local
    implications are actual clauses in the current derivation context. -/
theorem refuteOverfull (f : Cnf) (start : Nat) (path : List Nat)
    (edge : ∀ c ∈ upperEdges start path, c ∈ f)
    (leaf : [(terminal start path,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(start,false)] ∈ g ∧ t.cost ≤ path.length := by
  induction path generalizing start with
  | nil => exact ⟨f,.nil,leaf,Nat.le_refl _⟩
  | cons a rest ih =>
    obtain ⟨g,t,hm,ht⟩ := ih a
      (fun c hc => edge c (List.mem_cons_of_mem _ hc)) leaf
    have first : [(a,true),(start,false)] ∈ f := edge _ (by simp [upperEdges])
    let one : Trace g ([(start,false)] :: g) :=
      .res (s := true) (t.keep _ first) hm .nil
    refine ⟨_,t.thenDo one,by simp,?_⟩
    rw [Trace.costThen]
    have h1 : one.cost = 1 := rfl
    simp only [List.length_cons]
    omega

/-- Forward saturation is likewise one resolution per edge. -/
theorem propagateFull (f : Cnf) (start : Nat) (path : List Nat)
    (edge : ∀ c ∈ lowerEdges start path, c ∈ f)
    (root : [(start,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(terminal start path,true)] ∈ g ∧ t.cost ≤ path.length := by
  induction path generalizing f start with
  | nil => exact ⟨f,.nil,root,Nat.le_refl _⟩
  | cons a rest ih =>
    have first : [(start,false),(a,true)] ∈ f := edge _ (by simp [lowerEdges])
    let one : Trace f ([(a,true)] :: f) := .res (s := true) root first .nil
    obtain ⟨g,t,hm,ht⟩ := ih ([(a,true)] :: f) a
      (fun c hc => List.mem_cons_of_mem _ (edge c (List.mem_cons_of_mem _ hc))) (by simp)
    refine ⟨g,one.thenDo t,hm,?_⟩
    rw [Trace.costThen]
    have h1 : one.cost = 1 := rfl
    simp only [List.length_cons]
    omega

/-- Resolve a derived covering clause against the linked flat-exclusion units. -/
theorem closeCover (f : Cnf) (flats : List Nat)
    (cover : flats.map (fun a => (a,true)) ∈ f)
    (excluded : ∀ a ∈ flats, [(a,false)] ∈ f) :
    ∃ r : Refutation f, r.steps ≤ flats.length := by
  induction flats generalizing f with
  | nil => exact ⟨.done cover,Nat.le_refl _⟩
  | cons a rest ih =>
    let tail := (rest.map (fun b => (b,true))) ++ []
    have hm : [(a,false)] ∈ f := excluded a (by simp)
    obtain ⟨r,hr⟩ := ih (tail :: f) (by simp [tail])
      (fun b hb => List.mem_cons_of_mem _ (excluded b (by simp [hb])))
    refine ⟨.resolve cover hm r,?_⟩
    change 1 + r.steps ≤ rest.length + 1
    omega

end HittingXor.ER
