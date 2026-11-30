import HittingXor.CompactRefutation

namespace HittingXor.ER

theorem LiteralSupport.fresh (h : LiteralSupport F f) (fr : fresh v f) : fresh v F := by
  intro c hc l hl
  obtain ⟨d,hd,hm⟩ := h c hc l hl
  exact fr d hd l hm

/-- Trace with normalized extension clauses. The ordinary freshness and
    operand exclusions still apply; all gate literals are in the arena. -/
inductive CompactEmission (n : Nat) : Cnf → Cnf → Type
  | nil {f} : CompactEmission n f f
  | gate {f g v a b} : fresh v f → a.1 ≠ v → b.1 ≠ v → Bounded n (ext v a b) →
      CompactEmission n ((ext v a b).map (compact n) ++ f) g → CompactEmission n f g
  | truth {f g v} : fresh v f → v < n →
      CompactEmission n (compact n [(v,true)] :: f) g → CompactEmission n f g
  | batch {f h g} : CompactTrace n f h → CompactEmission n h g → CompactEmission n f g

def CompactEmission.lines : CompactEmission n f g → Nat
  | .nil => 0
  | .gate _ _ _ _ p => 3+p.lines
  | .truth _ _ p => 1+p.lines
  | .batch t p => t.lines+p.lines

theorem CompactEmission.lengthEq (p : CompactEmission n f g) :
    g.length = f.length+p.lines := by
  induction p with
  | nil => simp [lines]
  | @gate F G v a b _ _ _ _ p ih =>
    rw [ih]
    simp [ext,lines,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | truth _ _ _ ih => rw [ih]; simp [lines,Nat.add_assoc]
  | batch t _ ih => rw [ih,t.lengthEq]; simp [lines,Nat.add_assoc]

theorem CompactEmission.width (p : CompactEmission n f g) (hn : ∀ c ∈ f, c.length ≤ 2*n) :
    ∀ c ∈ g, c.length ≤ 2*n := by
  induction p with
  | nil => exact hn
  | gate _ _ _ _ _ ih =>
    apply ih
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      exact compact_length _ _
    · exact hn _ h
  | truth _ _ _ ih =>
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact compact_length _ _
    · exact hn _ h
  | batch t _ ih => exact ih (t.width hn)

theorem CompactEmission.models (p : CompactEmission n f g) (ρ : Valuation) (h : model ρ f) :
    ∃ σ, model σ g := by
  induction p generalizing ρ with
  | nil => exact ⟨ρ,h⟩
  | @gate F G v a b fr ha hb ran _ ih =>
    obtain ⟨σ,hs⟩ := gateModel h fr ha hb
    apply ih σ
    intro c hc
    rcases List.mem_append.mp hc with he | hf
    · apply (modelCompact n (ext v a b) ran).mpr _ c he
      exact fun d hd => hs d (List.mem_append.mpr (.inl hd))
    · exact hs c (List.mem_append.mpr (.inr hf))
  | @truth F G v fr small _ ih =>
    obtain ⟨σ,hs⟩ := truthModel h fr
    apply ih σ
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · have ran : Bounded n [[(v,true)]] := by
        intro c hc l hl
        obtain rfl := List.mem_singleton.mp hc
        obtain rfl := List.mem_singleton.mp hl
        exact small
      apply (modelCompact n [[(v,true)]] ran).mpr _
      · simp
      · intro d hd; obtain rfl := List.mem_singleton.mp hd; exact hs _ (List.mem_cons_self ..)
    · exact hs c (List.mem_cons_of_mem _ hm)
  | batch t _ ih => exact ih ρ (t.models h)

private theorem addSupport (n : Nat) (extra : Cnf) (h : LiteralSupport F f) :
    LiteralSupport (extra.map (compact n) ++ F) (extra++f) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with he | hm
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact ⟨d,List.mem_append.mpr (.inl hd),(compact_mem.mp hl).2⟩
  · obtain ⟨d,hd,h⟩ := h c hm l hl
    exact ⟨d,List.mem_append.mpr (.inr hd),h⟩

private theorem addEmbedding (n : Nat) (extra : Cnf) (emb : ∀ c ∈ f, compact n c ∈ F) :
    ∀ c ∈ extra++f, compact n c ∈ extra.map (compact n) ++ F := by
  intro d hd
  rcases List.mem_append.mp hd with he | hf
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d,he,rfl⟩))
  · exact List.mem_append.mpr (.inr (emb d hf))

/-- Replay a whole ordinary ER emission, not just the pure-resolution
    segments. Literal support transfers freshness even after the compact
    context gains intermediate normalized resolvents. -/
theorem Emission.replayCompact (e : Emission f g) (n : Nat) (arena : Bounded n g)
    {F : Cnf} (emb : ∀ c ∈ f, compact n c ∈ F) (supp : LiteralSupport F f) :
    ∃ G, ∃ p : CompactEmission n F G,
      p.lines ≤ 3*e.cost ∧ (∀ c ∈ g, compact n c ∈ G) ∧ LiteralSupport G g := by
  induction e generalizing F with
  | nil => exact ⟨F,.nil,by simp [CompactEmission.lines,Emission.cost],emb,supp⟩
  | @gate f g v a b fr ha hb rest ih =>
    have rn : Bounded n (ext v a b) := by
      intro c hc
      exact arena c (rest.keep _ (List.mem_append.mpr (.inl hc)))
    obtain ⟨G,p,cost,keep,hs⟩ := ih arena (addEmbedding n (ext v a b) emb)
      (addSupport n (ext v a b) supp)
    exact ⟨G,.gate (supp.fresh fr) ha hb rn p,by
      simp only [CompactEmission.lines,Emission.cost,Nat.mul_add,Nat.mul_one]; omega,keep,hs⟩
  | @truth f g v fr rest ih =>
    have small : v < n := arena [(v,true)] (rest.keep _ (List.mem_cons_self ..)) (v,true) (by simp)
    obtain ⟨G,p,cost,keep,hs⟩ := ih arena
      (F := compact n [(v,true)]::F)
      (addEmbedding n [[(v,true)]] emb) (addSupport n [[(v,true)]] supp)
    exact ⟨G,.truth (supp.fresh fr) small p,by
      simp only [CompactEmission.lines,Emission.cost,Nat.mul_add,Nat.mul_one]; omega,keep,hs⟩
  | batch t rest ih =>
    have extended : LiteralSupport F ([]++_) := supp
    obtain ⟨mid,ct,tc,ce,cs⟩ := t.replayCompactSupport n emb extended
    obtain ⟨G,p,cost,keep,hs⟩ := ih arena ce cs
    exact ⟨G,.batch ct p,by
      simp only [CompactEmission.lines,Emission.cost,Nat.mul_add]; omega,keep,hs⟩

/-- From an ordinary bounded extension proof ending in the empty clause,
    generate a checked normalized proof of width at most twice the arena
    and at most three retained clauses per source proof operation. -/
theorem Emission.compactRefutation (e : Emission f g) (empty : [] ∈ g)
    (n : Nat) (arena : Bounded n g) :
    ∃ G, ∃ p : CompactEmission n (f.map (compact n)) G,
      [] ∈ G ∧ p.lines ≤ 3*e.cost ∧ G.length ≤ f.length+3*e.cost ∧
      (∀ c ∈ G, c.length ≤ 2*n) ∧ ∀ ρ, ¬ model ρ f := by
  have source : Bounded n f := fun c hc => arena c (e.keep c hc)
  have sup : LiteralSupport (f.map (compact n)) f := by
    intro c hc l hl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact ⟨d,hd,(compact_mem.mp hl).2⟩
  obtain ⟨G,p,bound,keep,_⟩ := e.replayCompact n arena
    (F := f.map (compact n)) (fun c hc => List.mem_map.mpr ⟨c,hc,rfl⟩) sup
  have ep : [] ∈ G := by
    have z : compact n [] = [] := by simp [compact]
    exact z ▸ keep [] empty
  refine ⟨G,p,ep,bound,?_,?_,?_⟩
  · rw [p.lengthEq,List.length_map]
    omega
  · apply p.width
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact compact_length _ _
  · intro ρ h
    obtain ⟨σ,hs⟩ := p.models ρ ((modelCompact _ _ source).mpr h)
    obtain ⟨l,hm,_⟩ := hs [] ep
    simp at hm

end HittingXor.ER
