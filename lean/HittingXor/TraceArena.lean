import HittingXor.Circuit

namespace HittingXor.ER

/-- Remove irrelevant literals beyond a fixed gate arena. A resolution
    whose pivot is removed becomes one weakening. This lets subsequent
    circuit blocks allocate fresh variables without trusting an opaque
    existential trace to keep its intermediate clauses in range. -/
def cropClause (n : Nat) (c : Clause) : Clause :=
  c.filter fun l => decide (l.1 < n)

def cropCnf (n : Nat) (f : Cnf) : Cnf := f.map (cropClause n)

theorem cropClauseUnchanged (n : Nat) (c : Clause) (h : ∀ l ∈ c, l.1 < n) :
    cropClause n c = c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have hl := h l (List.mem_cons_self ..)
    have hr (r : Lit) (hr : r ∈ rest) := h r (List.mem_cons_of_mem _ hr)
    have e : cropClause n (l::rest) = l :: cropClause n rest := by simp [cropClause,hl]
    rw [e,ih hr]

theorem cropInput (n : Nat) (f : Cnf) (hf : Bounded n f) : cropCnf n f = f := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    have hl := cropClauseUnchanged n c (hf c (List.mem_cons_self ..))
    have hr : Bounded n rest := fun g h => hf g (List.mem_cons_of_mem _ h)
    change cropClause n c :: cropCnf n rest = c :: rest
    rw [hl,ih hr]

theorem cropBounded (n : Nat) (f : Cnf) : Bounded n (cropCnf n f) := by
  intro c hc l hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hc
  exact of_decide_eq_true ((List.mem_filter.mp hl).2)

private theorem precast {f g : Cnf} (e : f = g) (t : Trace f h) :
    (e ▸ t : Trace g h).cost = t.cost := by cases e; rfl

/-- Syntactic replay, not a semantic model or a new proof rule. -/
theorem Trace.crop (t : Trace f g) (n : Nat) :
    ∃ u : Trace (cropCnf n f) (cropCnf n g), u.cost = t.cost := by
  induction t with
  | nil => exact ⟨.nil,rfl⟩
  | @weak f g a b hm inc rest ih =>
    obtain ⟨u,hu⟩ := ih
    have h : cropClause n a ∈ cropCnf n f := List.mem_map.mpr ⟨a,hm,rfl⟩
    have sub (l : Lit) (hl : l ∈ cropClause n a) : l ∈ cropClause n b := by
      obtain ⟨hm,hn⟩ := List.mem_filter.mp hl
      exact List.mem_filter.mpr ⟨inc _ hm,hn⟩
    exact ⟨.weak h sub u,by simp [Trace.cost,hu]⟩
  | @res f g v a b s hl hr rest ih =>
    obtain ⟨u,hu⟩ := ih
    have cl : cropClause n ((v,s)::a) ∈ cropCnf n f := List.mem_map.mpr ⟨_,hl,rfl⟩
    have cr : cropClause n ((v,!s)::b) ∈ cropCnf n f := List.mem_map.mpr ⟨_,hr,rfl⟩
    have he : cropClause n (resolvent s a b) =
        resolvent s (cropClause n a) (cropClause n b) := by
      cases s <;> simp [cropClause,resolvent,List.filter_append]
    by_cases hv : v < n
    · have h1 : (v,s)::cropClause n a ∈ cropCnf n f := by
        simpa [cropClause,hv] using cl
      have h2 : (v,!s)::cropClause n b ∈ cropCnf n f := by
        simpa [cropClause,hv] using cr
      have e : cropCnf n (resolvent s a b :: f) =
          resolvent s (cropClause n a) (cropClause n b) :: cropCnf n f := by
        change cropClause n (resolvent s a b) :: _ = _
        rw [he]
        rfl
      refine ⟨.res h1 h2 (e ▸ u),?_⟩
      rw [Trace.cost,precast,hu,Trace.cost]
    · have h : cropClause n a ∈ cropCnf n f := by
        simpa [cropClause,hv] using cl
      have sub : ∀ l ∈ cropClause n a, l ∈ cropClause n (resolvent s a b) := by
        intro l hm
        rw [he]
        cases s <;> simp [resolvent,hm]
      exact ⟨.weak h sub u,by simp [Trace.cost,hu]⟩

/-- Keep the original input context and every bounded proved clause.
    The result contains no out-of-arena literals. -/
theorem Trace.keepArena (t : Trace f g) (hf : Bounded n f) :
    ∃ h, ∃ u : Trace f h, Bounded n h ∧ u.cost = t.cost ∧
      (∀ c ∈ g, (∀ l ∈ c, l.1 < n) -> c ∈ h) := by
  obtain ⟨u,hu⟩ := t.crop n
  let e := cropInput n f hf
  refine ⟨cropCnf n g,e ▸ u,cropBounded _ _,?_,?_⟩
  · rw [precast,hu]
  · intro c hm hc
    exact List.mem_map.mpr ⟨c,hm,cropClauseUnchanged n c hc⟩

end HittingXor.ER
