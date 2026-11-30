import Std.Tactic

namespace HittingXor.ER

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Cnf := List Clause
abbrev Valuation := Nat → Bool

def holds (ρ : Valuation) (l : Lit) : Prop := ρ l.1 = l.2
def satisfies (ρ : Valuation) (c : Clause) : Prop := ∃ l, l ∈ c ∧ holds ρ l
def model (ρ : Valuation) (f : Cnf) : Prop := ∀ c, c ∈ f → satisfies ρ c

def flip (a : Lit) : Lit := (a.1, !a.2)
def fresh (v : Nat) (f : Cnf) : Prop := ∀ c, c ∈ f → ∀ l, l ∈ c → l.1 ≠ v
def ext (v : Nat) (a b : Lit) : Cnf :=
  [[(v,true), flip a, flip b], [(v,false), a], [(v,false), b]]

/-- Only syntactic steps: membership, literal resolution and a fresh AND gate. -/
inductive Refutation : Cnf → Type
  | done {f} : [] ∈ f → Refutation f
  | resolve {f v a b} :
      (v,true) :: a ∈ f → (v,false) :: b ∈ f →
      Refutation ((a ++ b) :: f) → Refutation f
  | weaken {f a b} :
      a ∈ f → (∀ l, l ∈ a → l ∈ b) → Refutation (b :: f) → Refutation f
  | gate {f v a b} :
      fresh v f → a.1 ≠ v → b.1 ≠ v →
      Refutation (ext v a b ++ f) → Refutation f
  | truth {f v} : fresh v f → Refutation ([(v,true)] :: f) → Refutation f

private theorem addClause {ρ f c} (h : model ρ f) (hc : satisfies ρ c) :
    model ρ (c :: f) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hf
  · exact hc
  · exact h _ hf

private theorem resolveValid {ρ : Valuation} {v : Nat} {a b : Clause}
    (ap : satisfies ρ ((v,true) :: a)) (bp : satisfies ρ ((v,false) :: b)) :
    satisfies ρ (a ++ b) := by
  cases hv : ρ v with
  | false =>
    obtain ⟨l, hm, hl⟩ := ap
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [holds, hv] at hl
    · exact ⟨l, List.mem_append.mpr (Or.inl hm), hl⟩
  | true =>
    obtain ⟨l, hm, hl⟩ := bp
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [holds, hv] at hl
    · exact ⟨l, List.mem_append.mpr (Or.inr hm), hl⟩

private theorem flipValid {ρ : Valuation} {a : Lit} (ha : ¬ holds ρ a) :
    holds ρ (flip a) := by
  obtain ⟨v,s⟩ := a
  cases h : ρ v <;> cases s <;> simp_all [holds, flip]

private def change (ρ : Valuation) (v : Nat) (b : Bool) : Valuation :=
  fun i => if i = v then b else ρ i

private theorem preserve {ρ : Valuation} {f : Cnf} {v : Nat} {b : Bool}
    (h : model ρ f) (hf : fresh v f) : model (change ρ v b) f := by
  intro c hc
  obtain ⟨l, hm, hl⟩ := h c hc
  refine ⟨l, hm, ?_⟩
  simpa [holds, change, hf c hc l hm] using hl

theorem gateModel {ρ : Valuation} {f : Cnf} {v : Nat} {a b : Lit}
    (h : model ρ f) (hf : fresh v f) (ha : a.1 ≠ v) (hb : b.1 ≠ v) :
    ∃ σ, model σ (ext v a b ++ f) := by
  classical
  let σ := change ρ v (if holds ρ a ∧ holds ρ b then true else false)
  have eqA : holds σ a ↔ holds ρ a := by simp [σ, holds, change, ha]
  have eqB : holds σ b ↔ holds ρ b := by simp [σ, holds, change, hb]
  have yy : σ v = (if holds ρ a ∧ holds ρ b then true else false) := by simp [σ, change]
  refine ⟨σ, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with he | ho
  · simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · by_cases h1 : holds ρ a
      · by_cases h2 : holds ρ b
        · exact ⟨(v,true), by simp, yy.trans (if_pos ⟨h1,h2⟩)⟩
        · exact ⟨flip b, by simp, flipValid (fun hh => h2 (eqB.mp hh))⟩
      · exact ⟨flip a, by simp, flipValid (fun hh => h1 (eqA.mp hh))⟩
    · by_cases h1 : holds ρ a
      · exact ⟨a, by simp, eqA.mpr h1⟩
      · exact ⟨(v,false), by simp, yy.trans (if_neg (fun hh => h1 hh.1))⟩
    · by_cases h2 : holds ρ b
      · exact ⟨b, by simp, eqB.mpr h2⟩
      · exact ⟨(v,false), by simp, yy.trans (if_neg (fun hh => h2 hh.2))⟩
  · exact preserve h hf c ho

theorem truthModel {ρ : Valuation} {f : Cnf} {v : Nat}
    (h : model ρ f) (hf : fresh v f) :
    ∃ σ, model σ ([(v,true)] :: f) := by
  let σ := change ρ v true
  have ht : satisfies σ [(v,true)] :=
    ⟨(v,true), by simp, by simp [holds, σ, change]⟩
  exact ⟨σ,addClause (preserve h hf) ht⟩

theorem sound {f : Cnf} (r : Refutation f) : ∀ ρ, ¬ model ρ f := by
  induction r with
  | done mem =>
    intro ρ h
    obtain ⟨_, hm, _⟩ := h [] mem
    simp at hm
  | resolve left right _ ih =>
    intro ρ h
    exact ih ρ (addClause h (resolveValid (h _ left) (h _ right)))
  | weaken orig sub _ ih =>
    intro ρ h
    obtain ⟨l, hl, ht⟩ := h _ orig
    exact ih ρ (addClause h ⟨l, sub l hl, ht⟩)
  | gate hf ha hb _ ih =>
    intro ρ h
    obtain ⟨σ, hs⟩ := gateModel h hf ha hb
    exact ih σ hs
  | @truth f v hf _ ih =>
    intro ρ h
    obtain ⟨σ,hs⟩ := truthModel h hf
    exact ih σ hs

end HittingXor.ER
