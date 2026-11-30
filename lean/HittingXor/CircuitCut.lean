import HittingXor.GatePropagation

namespace HittingXor.ER

def Covered (xs : List Nat) (c : Clause) : Prop :=
  forall j, j ∈ xs -> (j,true) ∈ c ∨ (j,false) ∈ c

private theorem Covered.mono (h : Covered xs c)
    (inc : forall l, l ∈ c -> l ∈ c') : Covered xs c' :=
  fun j hm => (h j hm).imp (inc _) (inc _)

private theorem Cut.branch (xs : List Nat) (prior : List Nat) (h : Covered prior c)
    (finish : forall d, (forall l, l ∈ c -> l ∈ d) -> Covered (xs ++ prior) d ->
      ∃ t : Cut f d, t.within 0 b) :
    ∃ t : Cut f c, t.within xs.length b := by
  induction xs generalizing c prior with
  | nil =>
    exact finish c (fun _ hm => hm) (by simpa using h)
  | cons j tail ih =>
    have branch (sgn : Bool) : ∃ t : Cut f ((j,sgn)::c), t.within tail.length b := by
      have next : Covered (j::prior) ((j,sgn)::c) := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hm
        · cases sgn
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl (List.mem_cons_self ..)
        · exact h.mono (fun _ hl => List.mem_cons_of_mem _ hl) i hm
      apply ih (j::prior) next
      intro d inc cov
      apply finish d (fun l hl => inc l (List.mem_cons_of_mem _ hl))
      intro i hi
      exact cov i (by
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hi)
    obtain ⟨tp,hp⟩ := branch true
    obtain ⟨tn,hn⟩ := branch false
    exact ⟨.split j tp tn, hp, hn⟩

/-- Prove a local implication by splitting only on its explicit external inputs.
    Each leaf chooses an assignment consistent with the negated clause literals
    on the split inputs, then constructs its gate reasons by propagation.
    The caller supplies a truth-table fact, not clausal or RUP witnesses. -/
theorem Circuit.emitLocal (p : Circuit n k) (xs : List Nat)
    (input : forall j, j ∈ xs -> j < n)
    (denied : forall v : Valuation,
      ∃ i, n ≤ i ∧ p.available (fun j => xs.contains j) i = true ∧
        (i,p.evaluate v i) ∈ c) :
    ∃ g, ∃ t : Trace (p.output f) g, c ∈ g ∧
      t.cost + 2 ≤ (7*(k-n)+12) * 2^xs.length := by
  have build (d : Clause) (inc : forall l, l ∈ c -> l ∈ d) (cov : Covered xs d) :
      ∃ leaf : Cut (p.output f) d, leaf.within 0 (7*(k-n)+10) := by
    let v : Valuation := fun j => !d.contains (j,true)
    obtain ⟨i, hi, ok, hd⟩ := denied v
    apply p.conflictLeaf v (fun j => xs.contains j) (i := i) ?_ ?_ hi ok (inc _ hd)
    · intro j hj
      have hm : j ∈ xs := by simpa using hj
      change (j, !v j) ∈ d
      by_cases ht : (j,true) ∈ d
      · have he : (!v j) = true := by simp [v,ht]
        rwa [he]
      · have he : (!v j) = false := by simp [v,ht]
        rw [he]
        exact (cov j hm).resolve_left ht
    · intro j hj
      exact input j (by simpa using hj)
  obtain ⟨cut, hc⟩ := Cut.branch xs [] (by simp [Covered]) (by simpa using build)
  have hs := cut.build xs.length (7*(k-n)+10) hc
  simpa only [Nat.add_assoc] using hs

private def doubleInputXor : Circuit 1 4 :=
  .gate (0,true) (0,false) (by decide) (by decide) <|
  .gate (0,false) (0,true) (by decide) (by decide) <|
  .gate (1,false) (2,false) (by decide) (by decide) .stop

/-- A two-leaf XOR-cancellation proof using only gate definitions.
    No input clause or prebuilt trace for a leaf is supplied. -/
theorem doubleInputXorCancelled :
    ∃ g, ∃ t : Trace (doubleInputXor.output []) g, [(3,true)] ∈ g ∧ t.cost + 2 ≤ 66 := by
  apply doubleInputXor.emitLocal [0]
  · simp
  · intro v
    refine ⟨3, by decide, by decide, ?_⟩
    have hu : doubleInputXor.evaluate v 3 = true := by
      cases hv : v 0 <;> simp [doubleInputXor,Circuit.evaluate,evaluateAnd,signedValue,hv]
    simp [hu]

end HittingXor.ER
