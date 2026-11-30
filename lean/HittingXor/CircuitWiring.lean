import HittingXor.GatePropagation

namespace HittingXor.ER

abbrev Wiring (n base : Nat) := Fin n -> Fin base

def Wiring.next (w : Wiring n base) : Wiring (n+1) (base+1) :=
  fun i => if old : i.val < n then (w ⟨i.val,old⟩).castSucc else ⟨base,by omega⟩

def Wiring.lit (w : Wiring n base) (l : Lit) (h : l.1 < n) : Lit :=
  ((w ⟨l.1,h⟩).val,l.2)

def Agree (w : Wiring n base) (v v' : Valuation) : Prop :=
  forall i, v i.val = v' (w i).val

private theorem Agree.andGate (w : Wiring n base) (h : Agree w v v')
    (a b : Lit) (ha : a.1 < n) (hb : b.1 < n) :
    Agree w.next (evaluateAnd v n a b)
      (evaluateAnd v' base (w.lit a ha) (w.lit b hb)) := by
  intro i
  by_cases hi : i.val < n
  · have hl : i.val ≠ n := Nat.ne_of_lt hi
    have hr : (w ⟨i.val,hi⟩).val ≠ base := Nat.ne_of_lt (w ⟨i.val,hi⟩).isLt
    simpa [Wiring.next,hi,evaluateAnd,hl,hr] using h ⟨i.val,hi⟩
  · have eq : i.val = n := by have := i.isLt; omega
    have sa := h ⟨a.1,ha⟩
    have sb := h ⟨b.1,hb⟩
    simp [Wiring.next,hi,evaluateAnd,eq,signedValue,Wiring.lit,sa,sb]

structure Instance (k base : Nat) where
  finish : Nat
  circuit : Circuit base finish
  outputWires : Wiring k finish

/-- Rewire a gate template onto any existing wires. The map need not be
    injective: equal actual inputs are allowed. New gates remain consecutive. -/
def Circuit.instantiate (p : Circuit n k) (w : Wiring n base) : Instance k base :=
  match p with
  | .stop => ⟨base,.stop,w⟩
  | .gate a b ha hb rest =>
    let q := rest.instantiate w.next
    ⟨q.finish, .gate (w.lit a ha) (w.lit b hb) (w ⟨a.1,ha⟩).isLt (w ⟨b.1,hb⟩).isLt
      q.circuit, q.outputWires⟩

theorem Circuit.instantiateSize (p : Circuit n k) (w : Wiring n base) :
    (p.instantiate w).finish + n = base+k := by
  induction p generalizing base with
  | stop => simp [Circuit.instantiate, Nat.add_comm]
  | gate _ _ _ _ _ ih =>
    have hyp := ih w.next
    simp only [instantiate]
    omega

theorem Circuit.instantiateEvaluate (p : Circuit n k) (w : Wiring n base) (h : Agree w v v') :
    let q := p.instantiate w
    Agree q.outputWires (p.evaluate v) (q.circuit.evaluate v') := by
  induction p generalizing base v v' with
  | stop => exact h
  | gate a b ha hb rest ih =>
    exact ih w.next (h.andGate w a b ha hb)

def KnownTransfer (w : Wiring n base) (known actual : Nat -> Bool) : Prop :=
  forall i, known i.val = true -> actual (w i).val = true

private theorem KnownTransfer.andGate (w : Wiring n base)
    (h : KnownTransfer w known actual) (a b : Lit) (ha : a.1 < n) (hb : b.1 < n) :
    KnownTransfer w.next
      (fun i => if i = n then known a.1 && known b.1 else known i)
      (fun i => if i = base then actual (w.lit a ha).1 && actual (w.lit b hb).1 else actual i) := by
  intro i hn
  by_cases hi : i.val < n
  · have hl : i.val ≠ n := Nat.ne_of_lt hi
    have hr : (w ⟨i.val,hi⟩).val ≠ base := Nat.ne_of_lt (w ⟨i.val,hi⟩).isLt
    simpa [Wiring.next,hi,hl,hr] using h ⟨i.val,hi⟩ (by simpa [hl] using hn)
  · have eq : i.val = n := by have := i.isLt; omega
    have both : (known a.1 && known b.1) = true := by simpa [eq] using hn
    obtain ⟨hta,htb⟩ := Bool.and_eq_true_iff.mp both
    have sa := h ⟨a.1,ha⟩ hta
    have sb := h ⟨b.1,hb⟩ htb
    simp [Wiring.next,hi,Wiring.lit,sa,sb]

theorem Circuit.instantiateAvailable (p : Circuit n k) (w : Wiring n base)
    (h : KnownTransfer w known actual) :
    let q := p.instantiate w
    KnownTransfer q.outputWires (p.available known) (q.circuit.available actual) := by
  induction p generalizing base known actual with
  | stop => exact h
  | gate a b ha hb rest ih =>
    exact ih w.next (h.andGate w a b ha hb)

theorem Circuit.instantiateOldOutput (p : Circuit n k) (w : Wiring n base) (j : Fin k)
    (hj : j.val < n) :
    ((p.instantiate w).outputWires j).val = (w ⟨j.val,hj⟩).val := by
  induction p generalizing base with
  | stop => rfl
  | gate a b ha hb rest ih =>
    have key := ih w.next j (by omega)
    simpa [Circuit.instantiate,Wiring.next,hj] using key

theorem Circuit.instantiateFreshOutput (p : Circuit n k) (w : Wiring n base) (i : Fin k)
    (hi : n ≤ i.val) : base ≤ ((p.instantiate w).outputWires i).val := by
  induction p generalizing base with
  | stop => have := i.isLt; omega
  | @gate n k a b ha hb rest ih =>
    by_cases h : n+1 ≤ i.val
    · exact Nat.le_trans (by omega) (ih w.next i h)
    · have he : i.val = n := by omega
      have hz := rest.instantiateOldOutput w.next i (by omega)
      simp [Circuit.instantiate, hz, Wiring.next, he]

/-- A new template ID is shifted by the input arena difference; aliasing
    in the original input map cannot alias distinct new gates. -/
theorem Circuit.instantiateNewIndex (p : Circuit n k) (w : Wiring n base)
    (i : Fin k) (fresh : n ≤ i.val) :
    ((p.instantiate w).outputWires i).val = base + (i.val-n) := by
  induction p generalizing base with
  | stop => have := i.isLt; omega
  | @gate n k a b ha hb rest ih =>
    by_cases h : n+1 ≤ i.val
    · change ((rest.instantiate w.next).outputWires i).val = _
      rw [ih w.next i h]
      omega
    · have he : i.val = n := by omega
      have hz := rest.instantiateOldOutput w.next i (by omega)
      simp [Circuit.instantiate, hz, Wiring.next, he]

/-- Reuse a local circuit implication at arbitrary earlier wires. The
    emitted clauses use the actual IDs, even when mapped inputs coincide. -/
theorem Circuit.emitWiredRow (p : Circuit n k) (w : Wiring n base)
    (i : Fin k) (hi : n ≤ i.val) (v v' : Valuation) (hv : Agree w v v')
    (known actual : Nat -> Bool) (hk : KnownTransfer w known actual)
    (ready : p.available known i.val = true)
    (assumeInputs : forall j, actual j = true -> flip (j,v' j) ∈ c)
    (boundedInputs : forall j, actual j = true -> j < base)
    (goal : (((p.instantiate w).outputWires i).val,p.evaluate v i.val) ∈ c) :
    ∃ g, ∃ t : Trace ((p.instantiate w).circuit.output f) g,
      c ∈ g ∧ t.cost ≤ 7*(k-n)+10 := by
  let q := p.instantiate w
  have ev := p.instantiateEvaluate w hv i
  have av := p.instantiateAvailable w hk i ready
  have fr := p.instantiateFreshOutput w i hi
  have sz := p.instantiateSize w
  obtain ⟨cut, hcut⟩ := q.circuit.conflictLeaf (f := f) (d := 0)
    v' actual assumeInputs boundedInputs fr av (ev ▸ goal)
  obtain ⟨g,t,hm,hb⟩ := cut.build 0 (7*(q.finish-base)+10) hcut
  refine ⟨g,t,hm,?_⟩
  have he : q.finish-base = k-n := by change q.finish+n = base+k at sz; omega
  simp [he] at hb
  omega

theorem Circuit.availableAll (p : Circuit n k) (known : Nat -> Bool)
    (initial : ∀ j < n, known j = true) (i : Nat) (hi : i < k) :
    p.available known i = true := by
  induction p generalizing known with
  | stop => exact initial _ hi
  | @gate n k a b ha hb rest ih =>
    rw [Circuit.available]
    apply ih _ _ hi
    intro j hj
    by_cases eq : j = n
    · simp [eq, initial a.1 ha, initial b.1 hb]
    · simp [eq, initial j (by omega)]

end HittingXor.ER
