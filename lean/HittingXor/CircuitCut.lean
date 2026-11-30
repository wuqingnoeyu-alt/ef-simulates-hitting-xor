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

theorem Cut.withinIncrease (p : Cut f c) (h : p.within d b) (le : b ≤ b') :
    p.within d b' := by
  induction p generalizing d with
  | leaf t r => exact Nat.le_trans h le
  | split v hi lo ih il =>
    cases d with
    | zero => exact h
    | succ d => exact ⟨ih h.1,il h.2⟩


/-- Either the goal is made true by a propagated gate, or a previously
    derived premise is made false. Both close a local branch syntactically. -/
def Circuit.closesLocal (p : Circuit n k) (f : Cnf) (known : Nat -> Bool)
    (v : Valuation) (target : Clause) (w : Nat) : Prop :=
  (∃ i, n ≤ i ∧ p.available known i = true ∧ (i,p.evaluate v i) ∈ target) ∨
  (∃ q, q ∈ f ∧ q.length ≤ w ∧
    forall l, l ∈ q -> p.available known l.1 = true ∧ p.evaluate v l.1 = (!l.2))

/-- Compile a guarded local transition from its truth-table fact and
    earlier short clauses. The input cut depth is explicit, not word width. -/
theorem Circuit.emitLocalFrom (p : Circuit n k) (xs : List Nat)
    (input : forall j, j ∈ xs -> j < n)
    (rows : forall v : Valuation, p.closesLocal f (fun j => xs.contains j) v c w) :
    ∃ g, ∃ t : Trace (p.output f) g, c ∈ g ∧
      t.cost + 2 ≤ (7*(k-n)+3*w+12) * 2^xs.length := by
  have build (d : Clause) (inc : forall l, l ∈ c -> l ∈ d) (cov : Covered xs d) :
      ∃ leaf : Cut (p.output f) d, leaf.within 0 (7*(k-n)+3*w+10) := by
    let v : Valuation := fun j => !d.contains (j,true)
    let known : Nat -> Bool := fun j => xs.contains j
    have forced (j : Nat) (hj : known j = true) : flip (j,v j) ∈ d := by
      have hm : j ∈ xs := by simpa [known] using hj
      change (j, !v j) ∈ d
      by_cases ht : (j,true) ∈ d
      · have he : (!v j) = true := by simp [v,ht]
        rwa [he]
      · have he : (!v j) = false := by simp [v,ht]
        rw [he]
        exact (cov j hm).resolve_left ht
    have bd (j : Nat) (hj : known j = true) := input j (by simpa [known] using hj)
    rcases rows v with ⟨i,hi,ok,hd⟩ | ⟨q,hq,hw,hfalse⟩
    · obtain ⟨t,ht⟩ := p.conflictLeaf (d := 0) v known forced bd hi ok (inc _ hd)
      exact ⟨t,t.withinIncrease ht (by omega)⟩
    · obtain ⟨t,ht⟩ := p.premiseLeaf (d := 0) v known forced bd (p.keep f q hq) hw hfalse
      exact ⟨t,t.withinIncrease ht (by omega)⟩
  obtain ⟨cut,hc⟩ := Cut.branch xs [] (by simp [Covered]) (by simpa using build)
  simpa only [Nat.add_assoc] using cut.build xs.length (7*(k-n)+3*w+10) hc


/-- A goal literal fixes one input for every leaf. It need not be a
    derived unit, and does not increase the cut depth. -/
theorem Circuit.emitLocalPinned (p : Circuit n k) (xs : List Nat)
    (input : ∀ j ∈ xs, j < n) (raw : Fin n) (bit : Bool)
    (pin : (raw.val,!bit) ∈ c)
    (rows : ∀ v : Valuation, v raw.val = bit →
      p.closesLocal f (fun j => (j == raw.val) || xs.contains j) v c w) :
    ∃ g, ∃ t : Trace (p.output f) g, c ∈ g ∧
      t.cost + 2 ≤ (7*(k-n)+3*w+12) * 2^xs.length := by
  have build (d : Clause) (inc : ∀ l ∈ c, l ∈ d) (cov : Covered xs d) :
      ∃ leaf : Cut (p.output f) d, leaf.within 0 (7*(k-n)+3*w+10) := by
    let v : Valuation := fun j => if j = raw.val then bit else !d.contains (j,true)
    let known : Nat → Bool := fun j => (j == raw.val) || xs.contains j
    have forced (j : Nat) (hj : known j = true) : flip (j,v j) ∈ d := by
      by_cases same : j = raw.val
      · subst j
        change (raw.val, !(v raw.val)) ∈ d
        simpa [v] using inc _ pin
      · have hm : j ∈ xs := by simpa [known,same] using hj
        change (j,!v j) ∈ d
        by_cases hp : (j,true) ∈ d
        · simp [v,same,hp]
        · simpa [v,same,hp] using (cov j hm).resolve_left hp
    have bd (j : Nat) (hj : known j = true) : j < n := by
      by_cases same : j = raw.val
      · simp [same]
      · exact input _ (by simpa [known,same] using hj)
    rcases rows v (by simp [v]) with ⟨i,hi,ok,hd⟩ | ⟨q,hq,hw,hfalse⟩
    · obtain ⟨t,ht⟩ := p.conflictLeaf (d := 0) v known forced bd hi ok (inc _ hd)
      exact ⟨t,t.withinIncrease ht (by omega)⟩
    · obtain ⟨t,ht⟩ := p.premiseLeaf (d := 0) v known forced bd (p.keep f q hq) hw hfalse
      exact ⟨t,t.withinIncrease ht (by omega)⟩
  obtain ⟨cut,hc⟩ := Cut.branch xs [] (by simp [Covered]) (by simpa using build)
  simpa only [Nat.add_assoc] using cut.build xs.length (7*(k-n)+3*w+10) hc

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
  simpa using p.emitLocalFrom (f := f) (w := 0) xs input (fun v => Or.inl (denied v))

/-- Compile a local implication on earlier wires. The target literals
    supply some falsified bits; split only on the remaining wires. -/
theorem emitPinnedClause (xs : List Nat) (vTarget : Valuation)
    (consistent : ∀ l ∈ c, vTarget l.1 = !l.2)
    (rows : ∀ v : Valuation, (∀ l ∈ c, v l.1 = !l.2) ->
      ∃ r, r ∈ f ∧ r.length ≤ w ∧
        (∀ l ∈ r, l.1 ∈ xs ++ c.map Prod.fst ∧ v l.1 = !l.2)) :
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost + 2 ≤ (3*w+3) * 2^xs.length := by
  let prior := c.map Prod.fst
  have cov : Covered prior c := by
    intro j hj
    obtain ⟨⟨i,b⟩,hm,rfl⟩ := List.mem_map.mp hj
    cases b
    · exact Or.inr hm
    · exact Or.inl hm
  have build (d : Clause) (inc : ∀ l ∈ c, l ∈ d) (hd : Covered (xs ++ prior) d) :
      ∃ leaf : Cut f d, leaf.within 0 (3*w+1) := by
    let v : Valuation := fun j => if j ∈ prior then vTarget j else !d.contains (j,true)
    have hval (l : Lit) (hl : l ∈ c) : v l.1 = !l.2 := by
      have h : l.1 ∈ prior := List.mem_map.mpr ⟨l,hl,rfl⟩
      simpa [v,h] using consistent l hl
    obtain ⟨r,hr,hw,all⟩ := rows v hval
    have forced (i : Nat) (hi : i ∈ xs ++ prior) : (i,!v i) ∈ d := by
      by_cases h : i ∈ prior
      · obtain ⟨⟨j,b⟩,hm,rfl⟩ := List.mem_map.mp h
        have hv : v j = !b := hval _ hm
        simpa [hv] using inc _ hm
      · by_cases hp : (i,true) ∈ d
        · simp [v,h,hp]
        · have hn := (hd i hi).resolve_left hp
          simpa [v,h,hp] using hn
    let reason : Reason f d [] [] := ⟨r,hr,by
      intro l hl
      obtain ⟨hi,hv⟩ := all l hl
      have hf := forced _ hi
      simp only [forcedOn, List.not_mem_nil, or_false]
      simpa [flip,hv] using hf⟩
    exact ⟨.leaf .empty reason,by
      change 0 + 3*r.length + 1 ≤ 3*w+1
      omega⟩
  obtain ⟨cut,hc⟩ := Cut.branch xs prior cov build
  exact cut.build xs.length (3*w+1) hc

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
