import HittingXor.Emission

namespace HittingXor.ER

/-- An upper bound includes all original variables, including unused reserved IDs. -/
def Bounded (n : Nat) (f : Cnf) : Prop :=
  forall c, c ∈ f -> forall l, l ∈ c -> l.1 < n

theorem Bounded.fresh (h : Bounded n f) : fresh n f :=
  fun c hc l hl hv => (Nat.ne_of_lt (h c hc l hl)) hv

theorem Bounded.andGate (h : Bounded n f) (ha : a.1 < n) (hb : b.1 < n) :
    Bounded (n+1) (ext n a b ++ f) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with he | ho
  · simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    · rcases hl with rfl | rfl | rfl
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans ha (Nat.lt_succ_self _)
      · exact Nat.lt_trans hb (Nat.lt_succ_self _)
    · rcases hl with rfl | rfl
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans ha (Nat.lt_succ_self _)
    · rcases hl with rfl | rfl
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans hb (Nat.lt_succ_self _)
  · exact Nat.lt_trans (h c ho l hl) (Nat.lt_succ_self _)

/-- Instructions use absolute wire IDs. The inductive index disallows forward
    references independently of freshness of the initial formula. -/
inductive Circuit : Nat -> Nat -> Type
  | stop : Circuit n n
  | gate (a b : Lit) : a.1 < n -> b.1 < n -> Circuit (n+1) k -> Circuit n k

def Circuit.output : Circuit n k -> Cnf -> Cnf
  | .stop, f => f
  | @Circuit.gate n _ a b _ _ rest, f => rest.output (ext n a b ++ f)

theorem Circuit.outputMonotone (p : Circuit n m) (sub : ∀ c ∈ f, c ∈ g) :
    ∀ c ∈ p.output f, c ∈ p.output g := by
  induction p generalizing f g with
  | stop => exact sub
  | gate a b ha hb rest ih =>
    exact ih (fun c hc => List.mem_append.mpr ((List.mem_append.mp hc).imp_right (sub c)))

theorem Circuit.keep (p : Circuit n k) (f : Cnf) :
    forall c, c ∈ f -> c ∈ p.output f := by
  induction p generalizing f with
  | stop => exact fun _ h => h
  | gate _ _ _ _ r ih => exact fun c h => ih _ c (List.mem_append.mpr (Or.inr h))

theorem Circuit.outputBound (p : Circuit n k) (h : Bounded n f) :
    Bounded k (p.output f) := by
  induction p generalizing f with
  | stop => exact h
  | gate _ _ ha hb _ ih => exact ih (h.andGate ha hb)

def Circuit.close (p : Circuit n k) (hf : Bounded n f)
    (r : Refutation (p.output f)) : Refutation f :=
  match p with
  | .stop => r
  | .gate _ _ ha hb rest =>
    .gate hf.fresh (Nat.ne_of_lt ha) (Nat.ne_of_lt hb) (rest.close (hf.andGate ha hb) r)

theorem Circuit.closeSteps (p : Circuit n k) (hf : Bounded n f)
    (r : Refutation (p.output f)) : (p.close hf r).steps + n = r.steps + k := by
  induction p generalizing f with
  | stop => rfl
  | gate _ _ ha hb _ ih =>
    have h := ih (hf.andGate ha hb) r
    simp only [close, Refutation.steps]
    omega

theorem Circuit.clauseCount (p : Circuit n k) (f : Cnf) :
    (p.output f).length + 3 * n = f.length + 3 * k := by
  induction p generalizing f with
  | stop => rfl
  | @gate n k a b _ _ rest ih =>
    have h := ih (ext n a b ++ f)
    have hlen : (ext n a b).length = 3 := rfl
    rw [List.length_append, hlen] at h
    simp only [output]
    omega

def Circuit.thenDo (p : Circuit n m) (q : Circuit m k) : Circuit n k :=
  match p with
  | .stop => q
  | .gate a b ha hb rest => .gate a b ha hb (rest.thenDo q)

theorem Circuit.outputThen (p : Circuit n m) (q : Circuit m k) (f : Cnf) :
    (p.thenDo q).output f = q.output (p.output f) := by
  induction p generalizing f with
  | stop => rfl
  | gate _ _ _ _ _ ih => exact ih q _

/-- Feed allocated gates to the common append-only proof assembly. -/
def Circuit.emit (p : Circuit n k) (hf : Bounded n f) : Emission f (p.output f) :=
  match p with
  | .stop => .nil
  | .gate _ _ ha hb rest =>
    .gate hf.fresh (Nat.ne_of_lt ha) (Nat.ne_of_lt hb) (rest.emit (hf.andGate ha hb))

theorem Circuit.emitCost (p : Circuit n k) (hf : Bounded n f) :
    (p.emit hf).cost + n = k := by
  induction p generalizing f with
  | stop => simp [emit,Emission.cost]
  | gate _ _ ha hb _ ih =>
    have h := ih (hf.andGate ha hb)
    simp only [emit,Emission.cost]
    omega

/-- If arena already contains both this circuit's original definitions and
    a larger derivation context, the same gates need not be appended again. -/
theorem Circuit.outputSub (p : Circuit n k) (gateBase data arena : Cnf)
    (gates : forall c, c ∈ p.output gateBase -> c ∈ arena)
    (dataIn : forall c, c ∈ data -> c ∈ arena) :
    forall c, c ∈ p.output data -> c ∈ arena := by
  induction p generalizing gateBase data with
  | stop => exact dataIn
  | @gate n k a b ha hb rest ih =>
    apply ih (ext n a b ++ gateBase) (ext n a b ++ data) gates
    intro c hc
    rcases List.mem_append.mp hc with he | hd
    · exact gates c (rest.keep _ c (List.mem_append.mpr (Or.inl he)))
    · exact dataIn c hd


end HittingXor.ER
