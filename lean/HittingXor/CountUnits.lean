import HittingXor.PrefixWords
import HittingXor.TraceArena
import HittingXor.PrefixCountGates

namespace HittingXor.ER

private def unitsAsGateEvaluations (us : Clause) (available : ∀ u ∈ us, [u] ∈ f) :
    GateEvaluations f [] us :=
  match us with
  | [] => .empty
  | u :: rest => .push
      (unitsAsGateEvaluations rest (fun v hv => available v (List.mem_cons_of_mem _ hv)))
      ⟨[],available u (List.mem_cons_self ..),by simp⟩ (by simp)

/-- Evaluate the circuit on pinned input IDs once. All forced outputs are
    proved together by a shared resolution trace, not by replaying one
    independent propagation for every output bit. -/
theorem Circuit.emitEvaluatedUnits (p : Circuit n k) (hf : Bounded n f)
    (v : Valuation) (seeds : List Nat)
    (small : ∀ j ∈ seeds, j < n) (units : ∀ j ∈ seeds, [(j,v j)] ∈ f)
    (outputs : List (Fin k))
    (known : ∀ j ∈ outputs, p.available (fun i => decide (i ∈ seeds)) j.val = true) :
    ∃ g, ∃ e : Emission f g, Bounded k g ∧
      (∀ c ∈ p.output f, c ∈ g) ∧
      (∀ j ∈ outputs, [(j.val,p.evaluate v j.val)] ∈ g) ∧
      e.cost ≤ 8*(k-n)+7*seeds.length := by
  let us := seeds.map fun j => (j,v j)
  have hs : ∀ u ∈ us, [u] ∈ f := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact units j hj
  let start := unitsAsGateEvaluations us hs
  have forced (i : Nat) (hi : decide (i ∈ seeds) = true) :
      forcedOn [] us (i,v i) :=
    Or.inr (List.mem_map.mpr ⟨i,of_decide_eq_true hi,rfl⟩)
  have onlyInputs (i : Nat) (big : n ≤ i) (hi : decide (i ∈ seeds) = true) :
      (i,v i) ∈ us := by
    have := small i (of_decide_eq_true hi)
    omega
  obtain ⟨vs,proof,len,haveOut,_,_⟩ := p.propagate v
    (fun i => decide (i ∈ seeds)) start forced onlyInputs
  obtain ⟨h,t,hv,tc⟩ := proof.trail.replayUnits
  obtain ⟨g,r,bg,rc,keep⟩ := t.keepArena (p.outputBound hf)
  let tail : Emission (p.output f) g := .batch r .nil
  refine ⟨g,(p.emit hf).append tail,bg,tail.keep,?_,?_⟩
  · intro j hj
    have jj := (haveOut j.val (known j hj)).resolve_left (by simp)
    exact keep _ (hv _ jj) (by simp [j.isLt])
  · have ec := p.emitCost hf
    have bound := proof.linearBudget
    rw [show us.length = seeds.length by simp [us]] at len
    simp only [tail,Emission.costAppend,Emission.cost,rc]
    omega


private theorem availableThen (p : Circuit a b) (q : Circuit b c) (v : Nat → Bool) :
    (p.thenDo q).available v = q.available (p.available v) := by
  induction p generalizing v with
  | stop => rfl
  | gate _ _ _ _ _ ih => exact ih q _

theorem accumulateWordsKnown (terms : List (WidthWord base width))
    (start : WidthWord base width) (zero : Fin base) (known : Nat → Bool)
    (seed : known zero.val = true)
    (startKnown : ∀ i ∈ start.ids, known i.val = true)
    (termsKnown : ∀ w ∈ terms, ∀ i ∈ w.ids, known i.val = true) :
    let a := accumulateWords terms start zero
    ∀ i ∈ a.out.ids, a.circuit.available known i.val = true := by
  cases terms with
  | nil =>
    rw [accumulateWords]
    exact startKnown
  | cons t ts =>
    rw [accumulateWords]
    dsimp only
    let p := buildWord (pairWords start t) zero
    have ep : p.finish = base + 11*width := p.size.trans (by rw [pairWordsSize])
    have up : base ≤ p.finish := by omega
    let next : WidthWord p.finish width := ⟨p.sum,p.count.trans (pairWordsSize _ _)⟩
    let newTerms := ts.map (fun w => w.up up)
    have input (x : Fin base × Fin base) (hx : x ∈ pairWords start t) :
        known x.1.val = true ∧ known x.2.val = true := by
      exact ⟨startKnown _ (List.of_mem_zip hx).1,
        termsKnown t (List.mem_cons_self ..) _ (List.of_mem_zip hx).2⟩
    have main := buildWordKnown (pairWords start t) zero known seed input
    dsimp only at main
    have allKnown (w : WidthWord p.finish width) (hw : w ∈ newTerms)
        (i : Fin p.finish) (hi : i ∈ w.ids) : p.circuit.available known i.val = true := by
      obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (show w ∈ ts.map (fun u => u.up up) from hw)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (p.circuit.availableBelow known j.isLt).trans
        (termsKnown w (List.mem_cons_of_mem _ hw') j hj)
    let a := accumulateWords newTerms next (wordUp up zero)
    change ∀ i ∈ a.out.ids, (p.circuit.thenDo a.circuit).available known i.val = true
    rw [availableThen]
    exact accumulateWordsKnown newTerms next (wordUp up zero) (p.circuit.available known)
      ((p.circuit.availableBelow known zero.isLt).trans seed) (fun i hi => (main.1 i hi).2)
      allKnown
termination_by terms.length
decreasing_by simp_wf; simp_all [newTerms]

theorem countFromHitsKnown (width : Nat) (zero : Fin base) (hits : List (Nat × Fin base))
    (known : Nat → Bool) (seed : known zero.val = true)
    (sources : ∀ x ∈ hits, known x.2.val = true) :
    let a := countFromHits width zero hits
    ∀ i ∈ a.out.ids, a.circuit.available known i.val = true := by
  dsimp only [countFromHits]
  apply accumulateWordsKnown _ _ _ _ seed
  · intro i hi
    have e := (List.mem_replicate.mp hi).2
    simpa [e] using seed
  · intro w hw i hi
    obtain ⟨⟨s,h⟩,hm,rfl⟩ := List.mem_map.mp hw
    have hmem := List.mem_of_mem_take hi
    simp only [weightedWord,hitWord] at hi
    simp only [List.mem_append,List.mem_singleton] at hmem
    rcases hmem with (l|mid) | r
    · simpa [(List.mem_replicate.mp l).2] using seed
    · simpa [mid] using sources _ hm
    · simpa [(List.mem_replicate.mp r).2] using seed


/-- At the empty prefix, every projected affine condition is a constant.
    Use the two shared Boolean wires as its hit entry in the same count
    accumulator; no extra input wires or arbitrary count units. -/
def rootHits (n : Nat) (flats : List Affine.System) (truth zero : Fin base) :
    List (Nat × Fin base) :=
  flats.map fun rows =>
    let s := Affine.stagePlan n n rows
    (s.free,if Affine.holds s.rows [] then truth else zero)

private theorem rootHitSize (n : Nat) (flats : List Affine.System) (truth zero : Fin base)
    (x : Nat × Fin base) (hx : x ∈ rootHits n flats truth zero) : x.1 ≤ n := by
  obtain ⟨rs,_,rfl⟩ := List.mem_map.mp hx
  have h := (Affine.projectionSize n ⟨0,rs.map (Affine.reverseRow n)⟩).2
  simpa [Affine.stagePlan] using h

private theorem rootHitVolume (cert : Affine.Certificate n f) (truth zero : Fin base)
    (v : Valuation) (ht : v truth.val = true) (hz : v zero.val = false) :
    ((rootHits n cert.flats truth zero).map (fun (s,h) => 2^s * digit (v h.val))).sum =
      2^n := by
  rw [← cert.fullVolume]
  congr 1
  simp only [rootHits,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro rs _
  have h := Affine.stagePlanCount rs [] n
  simp only [List.length_nil,Nat.zero_add,List.reverse_nil,List.nil_append] at h
  rw [Affine.countCorrect]
  cases e : Affine.holds (Affine.stagePlan n n rs).rows [] <;> simpa [e,ht,hz] using h

/-- One-hot, little-endian encoding of a power-of-two capacity. -/
def capacityBits : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, 0 => true :: List.replicate w false
  | w+1, j+1 => false :: capacityBits w j

@[simp] theorem capacityBitsLength (w j : Nat) : (capacityBits w j).length = w := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih => cases j <;> simp [capacityBits,ih]

private theorem falseWordValue (w : Nat) : Word.value (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ,Word.value,digit,ih]

theorem capacityBitsValue (w j : Nat) (h : j < w) : Word.value (capacityBits w j) = 2^j := by
  induction w generalizing j with
  | zero => omega
  | succ w ih =>
    cases j with
    | zero => simp [capacityBits,Word.value,digit,falseWordValue]
    | succ j =>
      have bw := ih j (by omega)
      simp [capacityBits,Word.value,digit,bw,Nat.pow_succ,Nat.mul_comm]

private theorem valueInjOfLength (as bs : List Bool) (len : as.length = bs.length)
    (eq : Word.value as = Word.value bs) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have tail : as.length = bs.length := by simpa using len
      simp only [Word.value] at eq
      have same : a = b := by cases a <;> cases b <;> simp [digit] at eq ⊢ <;> omega
      subst b
      exact congrArg (List.cons a) (ih bs tail (by omega))

/-- Syntactic root-cap initialization: from the original certificate's volume
    identity and the two Boolean seeds, derive all real root count bit units
    by one chronological resolution trace. This is the empty-prefix count
    with its constant hit conditions specialized, not an assumed cap unit. -/
theorem emitRootCountUnits (cert : Affine.Certificate n f) (truth zero : Fin base)
    (hf : Bounded base f) (th : [(truth.val,true)] ∈ f) (zh : [(zero.val,false)] ∈ f)
    (distinct : truth.val ≠ zero.val) :
    let width := stageWordWidth n cert.flats.length
    let a := countFromHits width zero (rootHits n cert.flats truth zero)
    let v : Valuation := fun i => i == truth.val
    ∃ g, ∃ e : Emission f g, Bounded a.finish g ∧
      (∀ i ∈ a.out.ids, [(i.val,a.circuit.evaluate v i.val)] ∈ g) ∧
      readWord (a.circuit.evaluate v) a.out.ids = capacityBits width n ∧
      e.cost ≤ 8*(cert.flats.length*(11*width))+14 := by
  dsimp only
  let width := stageWordWidth n cert.flats.length
  let hits := rootHits n cert.flats truth zero
  let a := countFromHits width zero hits
  let v : Valuation := fun i => i == truth.val
  have tVal : v truth.val = true := by simp [v]
  have zVal : v zero.val = false := by
    simp [v, Ne.symm distinct]
  let seeds := [truth.val,zero.val]
  let known : Nat → Bool := fun j => decide (j ∈ seeds)
  have mem (j : Nat) (hj : j ∈ seeds) : j = truth.val ∨ j = zero.val := by
    simpa [seeds] using hj
  have hitKnown (x : Nat × Fin base) (hx : x ∈ hits) : known x.2.val = true := by
    obtain ⟨rs,_,rfl⟩ := List.mem_map.mp (show x ∈ rootHits n cert.flats truth zero from hx)
    dsimp only
    split <;> simp [known,seeds]
  have key := countFromHitsKnown width zero hits known (by simp [known,seeds]) hitKnown
  obtain ⟨g,e,range,_,units,cost⟩ :=
    a.circuit.emitEvaluatedUnits hf v seeds
      (fun j hj => (mem j hj).elim (fun e => e ▸ truth.isLt) (fun e => e ▸ zero.isLt))
      (fun j hj => by rcases mem j hj with rfl | rfl
                      · simpa only [tVal] using th
                      · simpa only [zVal] using zh) a.out.ids key
  have safe := (stageWordWidthSafe n cert.flats.length n (Nat.le_refl _)).1
  have shifts (x : Nat × Fin base) (hx : x ∈ hits) : x.1 < width :=
    Nat.lt_of_le_of_lt (rootHitSize n cert.flats truth zero x hx) safe
  have val := rootHitVolume cert truth zero v tVal zVal
  have rawFits : ((hits.map (fun (s,h) => 2^s * digit (v h.val))).sum) < 2^width := by
    change ((rootHits n cert.flats truth zero).map _).sum < _
    rw [val]
    have step : 2^n < 2^(n+1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2^n := Nat.pow_pos (by decide)
      omega
    exact Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide) (by omega))
  have full := countFromHitsNoWrap width zero hits v zVal shifts rawFits
  have aSize : a.finish = base + cert.flats.length*(11*width) := by
    simpa [hits,rootHits] using a.size
  rw [aSize, Nat.add_sub_cancel_left] at cost
  have bits : readWord (a.circuit.evaluate v) a.out.ids = capacityBits width n := by
    apply valueInjOfLength
    · simp [readWord,a.out.length]
    · exact full.trans (val.trans (capacityBitsValue width n safe).symm)
  exact ⟨g,e,range,units,bits,cost⟩

end HittingXor.ER
