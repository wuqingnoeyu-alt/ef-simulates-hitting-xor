import HittingXor.Emission
import HittingXor.Circuit

namespace HittingXor.ER

/-- Canonical clause over the proof arena: one position for each signed variable. -/
def signedArena (n : Nat) : Clause :=
  (List.range n).flatMap fun i => [(i,false),(i,true)]

@[simp] theorem signedArena_mem {n : Nat} (l : Lit) :
    l ∈ signedArena n ↔ l.1 < n := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [signedArena] <;> grind

theorem signedArena_length (n : Nat) : (signedArena n).length = 2*n := by
  have aux (xs : List Nat) :
      (xs.flatMap (fun i => [(i,false),(i,true)])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons,ih]; omega
  simp [signedArena,aux]

def compact (n : Nat) (c : Clause) : Clause :=
  (signedArena n).filter fun l => decide (l ∈ c)

@[simp] theorem compact_mem {n : Nat} {l : Lit} {c : Clause} :
    l ∈ compact n c ↔ l.1 < n ∧ l ∈ c := by
  simp [compact]

theorem compact_length (n : Nat) (c : Clause) : (compact n c).length ≤ 2*n := by
  unfold compact
  simpa [signedArena_length] using
    (List.length_filter_le (p := fun l => decide (l ∈ c)) (signedArena n))

def removePivot (l : Lit) (c : Clause) : Clause := c.filter fun k => decide (k ≠ l)

@[simp] theorem mem_removePivot {l k : Lit} {c : Clause} :
    k ∈ removePivot l c ↔ k ∈ c ∧ k ≠ l := by simp [removePivot]

/-- Set resolution appends the compact canonical resolvent, then weakening
    is separate. No semantic consequence or oracle step is available. -/
inductive CompactTrace (n : Nat) : Cnf → Cnf → Type
  | nil {f} : CompactTrace n f f
  | weak {f g a b} : a ∈ f → (∀ l ∈ a, l ∈ compact n b) →
      CompactTrace n (compact n b :: f) g → CompactTrace n f g
  | res {f g v a b} {s : Bool} :
      a ∈ f → b ∈ f → (v,s) ∈ a → (v,!s) ∈ b →
      (∀ l ∈ a, l.1 < n) → (∀ l ∈ b, l.1 < n) →
      CompactTrace n (compact n (removePivot (v,s) a ++ removePivot (v,!s) b) :: f) g →
      CompactTrace n f g

def CompactTrace.lines : CompactTrace n f g → Nat
  | .nil => 0
  | .weak _ _ rest => rest.lines+1
  | .res _ _ _ _ _ _ rest => rest.lines+1

theorem CompactTrace.keep (t : CompactTrace n f g) {c : Clause} (hm : c ∈ f) : c ∈ g := by
  induction t with
  | nil => exact hm
  | weak _ _ _ ih | res _ _ _ _ _ _ _ ih => exact ih (List.mem_cons_of_mem _ hm)

/-- Temporary compact resolvents cannot introduce earlier-absent
    literals. Keeping this invariant separately from clause embedding
    allows future fresh extension variables to remain fresh. -/
def LiteralSupport (fromCnf into : Cnf) : Prop :=
  ∀ c ∈ fromCnf, ∀ l ∈ c, ∃ d ∈ into, l ∈ d

theorem LiteralSupport.mono (h : LiteralSupport a b) (inc : ∀ c ∈ b, c ∈ d) :
    LiteralSupport a d := by
  intro c hc l hl
  obtain ⟨p,hp,hl⟩ := h c hc l hl
  exact ⟨p,inc _ hp,hl⟩

theorem LiteralSupport.compactCons (h : LiteralSupport F (extra++f)) (n : Nat) (c : Clause) :
    LiteralSupport (compact n c::F) (extra++(c::f)) := by
  intro a ha l hl
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨c,List.mem_append.mpr (.inr (List.mem_cons_self ..)),(compact_mem.mp hl).2⟩
  · obtain ⟨p,hp,hm⟩ := h a ha l hl
    exact ⟨p,List.mem_append.mpr ((List.mem_append.mp hp).imp_right (List.mem_cons_of_mem _)),hm⟩

/-- Every append-only list trace replays over a compact context at no more
    than twice its original line count. If the projection removes the pivot,
    one weakening of a projected premise suffices. -/
theorem Trace.replayCompactSupport (t : Trace f g) (n : Nat) {F : Cnf}
    (emb : ∀ c ∈ f, compact n c ∈ F) (keep : LiteralSupport F (extra++f)) :
    ∃ G, ∃ u : CompactTrace n F G,
      u.lines ≤ 2*t.cost ∧ (∀ c ∈ g, compact n c ∈ G) ∧ LiteralSupport G (extra++g) := by
  induction t generalizing F with
  | nil => exact ⟨F,.nil,by simp [CompactTrace.lines,Trace.cost],emb,keep⟩
  | @weak f g a b hm sub rest ih =>
    have inc (l : Lit) (hl : l ∈ compact n a) : l ∈ compact n b :=
      compact_mem.mpr ⟨(compact_mem.mp hl).1, sub _ (compact_mem.mp hl).2⟩
    have e (c : Clause) (hc : c ∈ b::f) : compact n c ∈ compact n b::F := by
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · exact List.mem_cons_of_mem _ (emb _ hc)
    obtain ⟨G,u,hu,hkeep,supp⟩ := ih e (keep.compactCons n b)
    exact ⟨G,.weak (emb _ hm) inc u,by simp only [CompactTrace.lines,Trace.cost]; omega,hkeep,supp⟩
  | @res f g v a b s hl hr rest ih =>
    let c := resolvent s a b
    have incl (l : Lit) (hl' : l ∈ a) : l ∈ c := by cases s <;> simp [c,resolvent,hl']
    have incr (l : Lit) (hr' : l ∈ b) : l ∈ c := by cases s <;> simp [c,resolvent,hr']
    have after {E : Cnf} (hin : ∀ z ∈ f, compact n z ∈ E) (z : Clause)
        (hz : z ∈ c::f) : compact n z ∈ compact n c::E := by
      rcases List.mem_cons.mp hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (hin _ hz)
    by_cases hv : v < n
    · let L := compact n ((v,s)::a)
      let R := compact n ((v,!s)::b)
      let raw := removePivot (v,s) L ++ removePivot (v,!s) R
      have hL : L ∈ F := emb _ hl
      have hR : R ∈ F := emb _ hr
      have pos : (v,s) ∈ L := compact_mem.mpr ⟨hv, by simp⟩
      have neg : (v,!s) ∈ R := compact_mem.mpr ⟨hv, by simp⟩
      have bL (l : Lit) (h : l ∈ L) : l.1 < n := (compact_mem.mp h).1
      have bR (l : Lit) (h : l ∈ R) : l.1 < n := (compact_mem.mp h).1
      have inc (l : Lit) (h : l ∈ compact n raw) : l ∈ compact n c := by
        obtain ⟨hn,h⟩ := compact_mem.mp h
        refine compact_mem.mpr ⟨hn,?_⟩
        rcases List.mem_append.mp h with h | h
        · obtain ⟨hm,hne⟩ := mem_removePivot.mp h
          exact incl _ ((List.mem_cons.mp (compact_mem.mp hm).2).resolve_left hne)
        · obtain ⟨hm,hne⟩ := mem_removePivot.mp h
          exact incr _ ((List.mem_cons.mp (compact_mem.mp hm).2).resolve_left hne)
      have temp : LiteralSupport (compact n raw::F) (extra++f) := by
        intro d hd l hm
        rcases List.mem_cons.mp hd with rfl | hd
        · rcases List.mem_append.mp (compact_mem.mp hm).2 with al | ar
          · exact keep L hL l (mem_removePivot.mp al).1
          · exact keep R hR l (mem_removePivot.mp ar).1
        · exact keep d hd l hm
      obtain ⟨G,u,hu,hkeep,supp⟩ := ih (after
        (fun z hz => List.mem_cons_of_mem (compact n raw) (emb z hz))) (temp.compactCons n c)
      let w : CompactTrace n (compact n raw::F) G :=
        .weak (List.mem_cons_self ..) inc u
      exact ⟨G,.res hL hR pos neg bL bR w,
        by simp only [CompactTrace.lines,Trace.cost,w]; omega,hkeep,supp⟩
    · have inc (l : Lit) (h : l ∈ compact n ((v,s)::a)) : l ∈ compact n c := by
        obtain ⟨hn,hm⟩ := compact_mem.mp h
        refine compact_mem.mpr ⟨hn, incl _ ?_⟩
        rcases List.mem_cons.mp hm with he | he
        · rw [he] at hn
          exact False.elim (hv hn)
        · exact he
      obtain ⟨G,u,hu,hkeep,supp⟩ := ih (after emb) (keep.compactCons n c)
      exact ⟨G,.weak (emb _ hl) inc u,by simp only [CompactTrace.lines,Trace.cost]; omega,hkeep,supp⟩

/-- Every append-only list trace replays over a compact context at no more
    than twice its original line count. If the projection removes the pivot,
    one weakening of a projected premise suffices. -/
theorem Trace.replayCompact (t : Trace f g) (n : Nat) {F : Cnf}
    (emb : ∀ c ∈ f, compact n c ∈ F) :
    ∃ G, ∃ u : CompactTrace n F G,
      u.lines ≤ 2*t.cost ∧ (∀ c ∈ g, compact n c ∈ G) := by
  have full : LiteralSupport F (F++f) := fun c hc l hl =>
    ⟨c,List.mem_append.mpr (.inl hc),hl⟩
  obtain ⟨G,u,lines,cover,_⟩ := t.replayCompactSupport n emb full
  exact ⟨G,u,lines,cover⟩

/-- No oracle is used: the compact rules preserve the same valuations as
    ordinary resolution and weakening. Bounded premises justify retaining
    each non-pivot literal in the canonical resolvent. -/
theorem CompactTrace.models (p : CompactTrace n f g) (h : model ρ f) :
    model ρ g := by
  have add {F : Cnf} {c : Clause} (hF : model ρ F) (hc : satisfies ρ c) :
      model ρ (c::F) := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hF d hd
  induction p with
  | nil => exact h
  | weak hm inc rest ih =>
    obtain ⟨l,hl,ht⟩ := h _ hm
    exact ih (add h ⟨l,inc _ hl,ht⟩)
  | @res f g v a b s ha hb _ _ ba bb rest ih =>
    apply ih
    apply add h
    by_cases eq : ρ v = s
    · obtain ⟨l,hl,ht⟩ := h _ hb
      have ne : l ≠ (v,!s) := by
        intro e
        rw [e] at ht
        cases s <;> simp_all [holds]
      exact ⟨l, compact_mem.mpr ⟨bb _ hl,
        List.mem_append.mpr (.inr (mem_removePivot.mpr ⟨hl,ne⟩))⟩,ht⟩
    · obtain ⟨l,hl,ht⟩ := h _ ha
      have ne : l ≠ (v,s) := by
        intro e
        rw [e] at ht
        exact eq ht
      exact ⟨l, compact_mem.mpr ⟨ba _ hl,
        List.mem_append.mpr (.inl (mem_removePivot.mpr ⟨hl,ne⟩))⟩,ht⟩

theorem CompactTrace.width {n : Nat} (p : CompactTrace n f g)
    (h : ∀ c ∈ f, c.length ≤ 2*n) : ∀ c ∈ g, c.length ≤ 2*n := by
  have add {F : Cnf} (hF : ∀ c ∈ F, c.length ≤ 2*n) (b : Clause) :
      ∀ c ∈ compact n b :: F, c.length ≤ 2*n := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact compact_length n _
    · exact hF c hc
  induction p with
  | nil => exact h
  | weak _ _ _ ih | res _ _ _ _ _ _ _ ih => exact ih (add h _)

theorem CompactTrace.lengthEq (p : CompactTrace n f g) :
    g.length = f.length + p.lines := by
  induction p with
  | nil => simp [CompactTrace.lines]
  | weak _ _ _ ih | res _ _ _ _ _ _ _ ih =>
    simp only [CompactTrace.lines, List.length_cons] at *
    omega

theorem modelCompact (n : Nat) (f : Cnf) (range : Bounded n f) :
    model ρ (f.map (compact n)) ↔ model ρ f := by
  constructor
  · intro h c hc
    obtain ⟨l,hl,ht⟩ := h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact ⟨l,(compact_mem.mp hl).2,ht⟩
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,ht⟩ := h _ hd
    exact ⟨l,compact_mem.mpr ⟨range _ hd _ hl,hl⟩,ht⟩

/-- A compact replay of a pure resolution/weakening refutation. This bound
    counts actual retained clauses; the variable and reference bit cost is
    separate from the width bound. -/
theorem Trace.compactRefutation (t : Trace f g) (hempty : [] ∈ g) (n : Nat)
    (hn : Bounded n f) :
    ∃ G, ∃ p : CompactTrace n (f.map (compact n)) G,
      [] ∈ G ∧ p.lines ≤ 2*t.cost ∧ G.length ≤ f.length + 2*t.cost ∧ (∀ c ∈ G, c.length ≤ 2*n) ∧
      (∀ ρ, model ρ (f.map (compact n)) ↔ model ρ f) := by
  obtain ⟨G,p,hp,keep⟩ := t.replayCompact n
    (F := f.map (compact n)) (fun c hc => List.mem_map.mpr ⟨c,hc,rfl⟩)
  have eq : compact n [] = [] := by simp [compact]
  refine ⟨G,p,eq ▸ keep [] hempty, hp, ?_, ?_, ?_⟩
  · rw [p.lengthEq, List.length_map]
    omega
  · apply p.width
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact compact_length _ _
  · intro ρ
    exact modelCompact n f hn

end HittingXor.ER
