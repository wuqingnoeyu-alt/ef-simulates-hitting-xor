import HittingXor.RupResolution

namespace HittingXor.ER

/-- Given the guarded zero clauses for the two input parity bits, use the
    zero row of their already-emitted XOR relation to derive the next guarded
    zero clause. No extra guard assumption is added to the formula. -/
theorem guardedXorZero (guards : Clause) (a b c : Nat)
    (left : (a,false) :: guards ∈ f) (right : (b,false) :: guards ∈ f)
    (xorRow : [(c,false),(a,true),(b,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, (c,false) :: guards ∈ g ∧
      t.cost ≤ 6*guards.length+12 := by
  let target : Clause := (c,false) :: guards
  let ra : Reason f target [] [(a,false)] :=
    ⟨guards,left,fun l h => Or.inl (List.mem_cons_of_mem _ h)⟩
  let rb : Reason f target [(a,false)] [(b,false)] :=
    ⟨guards,right,fun l h => Or.inl (List.mem_cons_of_mem _ h)⟩
  let trail : Trail f target [(b,false),(a,false)] := .push (.push .empty ra) rb
  let denied : Reason f target [(b,false),(a,false)] [] :=
    ⟨[(c,false),(a,true),(b,true)],xorRow,by
      intro lit h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr (by simp [flip])
      · exact Or.inr (by simp [flip])⟩
  obtain ⟨g,t,hm,hc⟩ := rupResolution trail denied
  have sz : trail.work = 6*guards.length+2 := by
    dsimp [trail,Trail.work,ra,rb]
    omega
  rw [sz] at hc
  exact ⟨g,t,hm,by simpa [denied] using hc⟩

/-- One selected row in the proof compiler. The first field is its
    violation wire; the second is the normalized accumulated parity wire. -/
abbrev WitnessStep := Nat × Nat

/-- A zero-row clause is required for each successive normalization. -/
def witnessXorRows (seed : Nat) : List WitnessStep → Cnf
  | [] => []
  | (term,next) :: tail => [(next,false),(seed,true),(term,true)] ::
      witnessXorRows next tail

def witnessAccumulator (seed : Nat) : List WitnessStep → Nat
  | [] => seed
  | (_,next) :: tail => witnessAccumulator next tail

/-- Propagate the affine witness under an arbitrary common guard. The
    chronological trace references each earlier accumulator, not its proof. -/
theorem propagateWitnessZero (guards : Clause) (seed : Nat) (steps : List WitnessStep)
    (start : (seed,false) :: guards ∈ f)
    (terms : ∀ p ∈ steps, (p.1,false) :: guards ∈ f)
    (rows : ∀ c ∈ witnessXorRows seed steps, c ∈ f) :
    ∃ g, ∃ t : Trace f g, (witnessAccumulator seed steps,false) :: guards ∈ g ∧
      t.cost ≤ steps.length * (6*guards.length+12) := by
  induction steps generalizing f seed with
  | nil => exact ⟨f,.nil,start,by simp [Trace.cost]⟩
  | cons pair rest ih =>
    obtain ⟨term,next⟩ := pair
    have hterm := terms (term,next) (by simp)
    have hx := rows [(next,false),(seed,true),(term,true)] (by simp [witnessXorRows])
    obtain ⟨mid,t,hn,ht⟩ := guardedXorZero guards seed term next start hterm hx
    obtain ⟨g,u,hg,hu⟩ := ih next hn
      (fun p hp => t.keep _ (terms p (List.mem_cons_of_mem _ hp)))
      (fun c hc => t.keep _ (rows c (List.mem_cons_of_mem _ hc)))
    refine ⟨g,t.thenDo u,hg,?_⟩
    rw [Trace.costThen,List.length_cons,Nat.add_mul]
    omega

/-- Closing a normalized contradiction needs only one further resolution step:
    the computed accumulator is also known to be the constant one. -/
theorem closeWitnessConflict (guards : Clause) (seed : Nat) (steps : List WitnessStep)
    (start : (seed,false) :: guards ∈ f)
    (terms : ∀ p ∈ steps, (p.1,false) :: guards ∈ f)
    (rows : ∀ c ∈ witnessXorRows seed steps, c ∈ f)
    (constantOne : [(witnessAccumulator seed steps,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, guards ∈ g ∧
      t.cost ≤ steps.length * (6*guards.length+12) + 1 := by
  obtain ⟨g,t,h,ht⟩ := propagateWitnessZero guards seed steps start terms rows
  have h1 := t.keep _ constantOne
  let endStep : Trace g (guards :: g) := .res (s := true) h1 h .nil
  refine ⟨guards :: g,t.thenDo endStep,List.mem_cons_self ..,?_⟩
  rw [Trace.costThen]
  change t.cost + (1+0) ≤ _
  omega

end HittingXor.ER
