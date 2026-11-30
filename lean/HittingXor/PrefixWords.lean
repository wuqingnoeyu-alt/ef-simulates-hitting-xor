import HittingXor.AdderGates
import HittingXor.CircuitWiring

namespace HittingXor.ER

/-- The ordinary column plus two inversion copies, so all external
    inputs and outputs are positive wire IDs. -/
def posAdder : Circuit 3 14 :=
  fullAdder.thenDo
    (.gate (8,false) (8,false) (by decide) (by decide) <|
     .gate (11,false) (11,false) (by decide) (by decide) .stop)

theorem posAdderBits (v : Valuation) :
    (posAdder.evaluate v 12,posAdder.evaluate v 13) =
      HittingXor.addBit (v 0) (v 1) (v 2) := by
  rw [show posAdder = fullAdder.thenDo _ from rfl, Circuit.evaluateThen]
  have h := fullAdderBits v
  simp only [Circuit.evaluate,evaluateAnd,signedValue]
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp_all [HittingXor.addBit]

structure WordLayout (base width : Nat) where
  finish : Nat
  circuit : Circuit base finish
  sum : List (Fin finish)
  carry : Fin finish
  count : sum.length = width
  size : finish = base + 11*width

def wordUp (h : n ≤ m) (x : Fin n) : Fin m := ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩

def wordColumnInputs (a b c : Fin n) : Wiring 3 n :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

theorem wordColumnEvaluation (a b c : Fin n) (v : Valuation) :
    let q := posAdder.instantiate (wordColumnInputs a b c)
    (q.circuit.evaluate v (q.outputWires 12).val,
      q.circuit.evaluate v (q.outputWires 13).val) = HittingXor.addBit (v a.val) (v b.val) (v c.val) := by
  dsimp only
  let w := wordColumnInputs a b c
  let val : Valuation := fun i => if h : i < 3 then v (w ⟨i,h⟩).val else false
  have agree : Agree w val v := by intro i; simp [val,i.isLt]
  have hv := posAdder.instantiateEvaluate w agree
  rw [← hv 12,← hv 13]
  change (posAdder.evaluate val 12,posAdder.evaluate val 13) = _
  rw [posAdderBits]
  rfl

theorem wordColumnSize (w : Wiring 3 base) :
    (posAdder.instantiate w).finish = base+11 := by
  have h := posAdder.instantiateSize w
  omega

/-- Build one deterministic ripple over paired little-endian input IDs.
    This layout is reusable when several proofs must refer to precisely
    the same sum wire, rather than fresh existential alternatives. -/
def buildWord (xs : List (Fin base × Fin base)) (carry : Fin base) :
    WordLayout base xs.length :=
  match xs with
  | [] => ⟨base,.stop,[],carry,rfl,by simp⟩
  | (a,b)::xs =>
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have up : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := xs.map (fun x => (wordUp up x.1,wordUp up x.2))
    let r := buildWord ys (q.outputWires 13)
    have grow : q.finish ≤ r.finish := by rw [r.size]; omega
    ⟨r.finish,q.circuit.thenDo r.circuit,wordUp grow (q.outputWires 12)::r.sum,r.carry,
      by simp [r.count,ys], by have e : q.finish = base+11 := wordColumnSize w; rw [r.size]; simp [ys,Nat.mul_succ]; omega⟩
termination_by xs.length
decreasing_by simp [ys]

private theorem availableColumn (a b c : Fin base) (known : Nat → Bool)
    (x : known a.val = true) (y : known b.val = true) (z : known c.val = true)
    (i : Fin 14) (out : i = 12 ∨ i = 13) :
    let q := posAdder.instantiate (wordColumnInputs a b c)
    q.circuit.available known (q.outputWires i).val = true := by
  dsimp only
  apply posAdder.instantiateAvailable (wordColumnInputs a b c)
    (known := fun _ => true)
  · intro idx _
    have j : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by have := idx.isLt; omega
    rcases j with j | j | j <;> simp [wordColumnInputs,j,x,y,z]
  · rcases out with rfl | rfl <;> decide

private theorem wordAvailableThen (p : Circuit n m) (q : Circuit m k) (v : Nat → Bool) :
    (p.thenDo q).available v = q.available (p.available v) := by
  induction p generalizing v with
  | stop => rfl
  | gate _ _ _ _ _ ih => exact ih q _

theorem buildWordKnown (xs : List (Fin base × Fin base)) (carry : Fin base) (known : Nat → Bool)
    (seed : known carry.val = true)
    (inputs : ∀ x ∈ xs, known x.1.val = true ∧ known x.2.val = true) :
    let p := buildWord xs carry
    (∀ w ∈ p.sum, base ≤ w.val ∧ p.circuit.available known w.val = true) ∧
    p.circuit.available known p.carry.val = true := by
  cases xs with
  | nil => rw [buildWord]; exact ⟨by simp,seed⟩
  | cons x xs =>
    obtain ⟨a,b⟩ := x
    rw [buildWord]
    dsimp only
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have up : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := xs.map (fun x => (wordUp up x.1,wordUp up x.2))
    let r := buildWord ys (q.outputWires 13)
    have grow : q.finish ≤ r.finish := by rw [r.size]; omega
    obtain ⟨l,rh⟩ := inputs (a,b) (List.mem_cons_self ..)
    have atSum : q.circuit.available known (q.outputWires 12).val = true :=
      availableColumn a b carry known l rh seed 12 (.inl rfl)
    have atCarry : q.circuit.available known (q.outputWires 13).val = true :=
      availableColumn a b carry known l rh seed 13 (.inr rfl)
    have tail (x : Fin q.finish × Fin q.finish) (hx : x ∈ ys) :
        q.circuit.available known x.1.val = true ∧ q.circuit.available known x.2.val = true := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨p,s⟩ := inputs v (List.mem_cons_of_mem _ hv)
      exact ⟨(q.circuit.availableBelow _ v.1.isLt).trans p,
        (q.circuit.availableBelow _ v.2.isLt).trans s⟩
    have h := buildWordKnown ys (q.outputWires 13) (q.circuit.available known) atCarry tail
    dsimp only at h
    change (∀ w ∈ wordUp grow (q.outputWires 12)::r.sum,
      base ≤ w.val ∧ (q.circuit.thenDo r.circuit).available known w.val = true) ∧
      (q.circuit.thenDo r.circuit).available known r.carry.val = true
    rw [wordAvailableThen]
    refine ⟨?_,h.2⟩
    intro out ho
    rcases List.mem_cons.mp ho with rfl | rest
    · exact ⟨posAdder.instantiateFreshOutput w 12 (by decide),
        (r.circuit.availableBelow _ (q.outputWires 12).isLt).trans atSum⟩
    · exact ⟨Nat.le_trans up (h.1 out rest).1,(h.1 out rest).2⟩
termination_by xs.length
decreasing_by
  simp_wf
  simp_all [ys]

def readWord (v : Valuation) (ids : List (Fin n)) : List Bool :=
  ids.map (fun i => v i.val)

/-- Each output wire, including the last carry, realizes the ordinary
    mathematical ripple recurrence under *every* input valuation. -/
theorem buildWordBits (xs : List (Fin base × Fin base)) (carry : Fin base) (v : Valuation) :
    let p := buildWord xs carry
    (readWord (p.circuit.evaluate v) p.sum,p.circuit.evaluate v p.carry.val) =
      Word.ripple (xs.map (fun x => v x.1.val)) (xs.map (fun x => v x.2.val)) (v carry.val) := by
  cases xs with
  | nil => rw [buildWord]; rfl
  | cons x xs =>
    obtain ⟨a,b⟩ := x
    rw [buildWord]
    dsimp only
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have up : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := xs.map (fun x => (wordUp up x.1,wordUp up x.2))
    let r := buildWord ys (q.outputWires 13)
    let v' := q.circuit.evaluate v
    have same : ∀ (i : Fin base), v' (wordUp up i).val = v i.val :=
      fun i => q.circuit.evaluateBelow v i.isLt
    have l : ys.map (fun x => v' x.1.val) = xs.map (fun x => v x.1.val) := by
      simp [ys,List.map_map,Function.comp_def,same]
    have rr : ys.map (fun x => v' x.2.val) = xs.map (fun x => v x.2.val) := by
      simp [ys,List.map_map,Function.comp_def,same]
    have e := wordColumnEvaluation a b carry v
    change (v' (q.outputWires 12).val,v' (q.outputWires 13).val) =
      HittingXor.addBit (v a.val) (v b.val) (v carry.val) at e
    have h := buildWordBits ys (q.outputWires 13) v'
    dsimp only at h
    rw [l,rr] at h
    have first := congrArg Prod.fst e
    have cin := congrArg Prod.snd e
    have a₁ := congrArg Prod.fst h
    have a₂ := congrArg Prod.snd h
    simp only [Prod.fst,Prod.snd] at first cin a₁ a₂
    change (readWord ((q.circuit.thenDo r.circuit).evaluate v)
      (wordUp (by rw [r.size]; omega) (q.outputWires 12)::r.sum),
      (q.circuit.thenDo r.circuit).evaluate v r.carry.val) = _
    rw [Circuit.evaluateThen]
    change (r.circuit.evaluate v' (q.outputWires 12).val ::
      readWord (r.circuit.evaluate v') r.sum,
      r.circuit.evaluate v' r.carry.val) = _
    rw [r.circuit.evaluateBelow v' (q.outputWires 12).isLt, first, a₁, a₂, cin]
    rfl
termination_by xs.length
decreasing_by simp [ys]

/-- A term of weight 2^shift uses the existing hit wire at one place and
    the shared zero wire everywhere else. It allocates no extra variables. -/
def weightedWord (width shift : Nat) (zero hit : Fin base) : List (Fin base) :=
  (List.replicate shift zero ++ [hit] ++ List.replicate width zero).take width

theorem weightedWordLength (width shift : Nat) (zero hit : Fin base) :
    (weightedWord width shift zero hit).length = width := by
  simp [weightedWord]
  omega

private theorem valueReplicateFalse (n : Nat) :
    Word.value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Word.value,digit,ih]

private theorem valueWeighted (shift tail : Nat) (b : Bool) :
    Word.value (List.replicate shift false ++ b :: List.replicate tail false) =
      2^shift * digit b := by
  induction shift with
  | zero => simp [Word.value,valueReplicateFalse]
  | succ n ih => simp [List.replicate_succ,Word.value,ih,digit,Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem weightedWordValue (width shift : Nat) (zero hit : Fin base) (v : Valuation)
    (hz : v zero.val = false) (hs : shift < width) :
    Word.value (readWord v (weightedWord width shift zero hit)) =
      2^shift * digit (v hit.val) := by
  have eq : (List.replicate shift zero ++ [hit] ++ List.replicate width zero).take width =
      List.replicate shift zero ++ hit :: List.replicate (width-(shift+1)) zero := by
    let front := List.replicate shift zero ++ [hit]
    have hs' : front.length = shift+1 := by simp [front]
    have he : front.length + (width-front.length) = width := by omega
    calc
      (front ++ List.replicate width zero).take width =
          (front ++ List.replicate width zero).take (front.length + (width-front.length)) :=
        congrArg (fun n => (front ++ List.replicate width zero).take n) he.symm
      _ = _ := by rw [List.take_append]; simp [List.take_replicate,hs',front,List.append_assoc,Nat.min_eq_left (Nat.sub_le _ _)]
  rw [weightedWord,eq]
  simp only [readWord,List.map_append,List.map_cons,List.map_replicate,hz]
  exact valueWeighted shift (width-(shift+1)) (v hit.val)

theorem buildWordExact (xs : List (Fin base × Fin base)) (carry : Fin base) (v : Valuation) :
    let p := buildWord xs carry
    let ev := p.circuit.evaluate v
    Word.value (readWord ev p.sum) + 2^xs.length * digit (ev p.carry.val) =
      Word.value (xs.map (fun x => v x.1.val)) +
      Word.value (xs.map (fun x => v x.2.val)) + digit (v carry.val) := by
  dsimp only
  have ev := buildWordBits xs carry v
  dsimp only at ev
  have ls := congrArg Prod.fst ev
  have rs := congrArg Prod.snd ev
  dsimp only at ls rs
  rw [ls,rs]
  simpa using Word.rippleExact (xs.map (fun x => v x.1.val)) (xs.map (fun x => v x.2.val))
    (v carry.val) (by simp)

structure WidthWord (base width : Nat) where
  ids : List (Fin base)
  length : ids.length = width

/-- Canonical count term: the same layout is consumed by both the boundary
    proof and the deterministic count accumulator. -/
def hitWord (width shift : Nat) (zero hit : Fin base) : WidthWord base width :=
  ⟨weightedWord width shift zero hit,weightedWordLength width shift zero hit⟩

def WidthWord.up (p : WidthWord base width) (h : base ≤ next) : WidthWord next width :=
  ⟨p.ids.map (wordUp h),by simp [p.length]⟩

def WidthWord.value (w : WidthWord base width) (v : Valuation) : Nat :=
  Word.value (readWord v w.ids)

theorem WidthWord.valueBelow (w : WidthWord n width) (p : Circuit n m) (le : n ≤ m)
    (v : Valuation) : (w.up le).value (p.evaluate v) = w.value v := by
  have eq : readWord (p.evaluate v) (w.up le).ids = readWord v w.ids := by
    simp only [readWord,WidthWord.up,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i _
    exact p.evaluateBelow _ i.isLt
  simp [WidthWord.value,eq]

def pairWords (a b : WidthWord base width) : List (Fin base × Fin base) :=
  a.ids.zip b.ids

@[simp] theorem pairWordsSize (a b : WidthWord base width) :
    (pairWords a b).length = width := by simp [pairWords,a.length,b.length]

private theorem zipRead {α β γ : Type} (a : List α) (b : List β) (h : a.length = b.length)
    (v : α → γ) (w : β → γ) :
    ((a.zip b).map (fun x => v x.1)) = a.map v ∧
    ((a.zip b).map (fun x => w x.2)) = b.map w := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨l,r⟩ := ih ys (by simpa using h)
      simp [List.zip_cons_cons,l,r]

theorem buildWordMod (a b : WidthWord base width) (zero : Fin base)
    (v : Valuation) (hz : v zero.val = false) :
    let p := buildWord (pairWords a b) zero
    Word.value (readWord (p.circuit.evaluate v) p.sum) =
      (a.value v + b.value v) % 2^width := by
  dsimp only
  let p := buildWord (pairWords a b) zero
  have h := buildWordExact (pairWords a b) zero v
  dsimp only at h
  obtain ⟨l,r⟩ := zipRead a.ids b.ids (a.length.trans b.length.symm)
    (fun i => v i.val) (fun i => v i.val)
  have l' : ((pairWords a b).map (fun x => v x.1.val)) = readWord v a.ids := l
  have r' : ((pairWords a b).map (fun x => v x.2.val)) = readWord v b.ids := r
  simp only [l',r',pairWordsSize,hz] at h
  have len : (readWord (p.circuit.evaluate v) p.sum).length = width := by
    simp only [readWord,List.length_map,p.count,pairWordsSize]
  have bound := Word.valueBound (readWord (p.circuit.evaluate v) p.sum)
  rw [len] at bound
  have same := congrArg (fun n => n % 2^width) h
  change (Word.value (readWord (p.circuit.evaluate v) p.sum) +
      2^width * digit (p.circuit.evaluate v p.carry.val)) % 2^width =
    (a.value v + b.value v + digit false) % 2^width at same
  simpa [Nat.mul_comm (2^width),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound,digit] using same

structure Accumulator (base width terms : Nat) where
  finish : Nat
  circuit : Circuit base finish
  out : WidthWord finish width
  size : finish = base + terms*(11*width)

/-- Left-fold accumulation on the same arena. No duplicate widening gates
    are allocated: widening preserves the exact previously emitted IDs. -/
def accumulateWords (terms : List (WidthWord base width))
    (start : WidthWord base width) (zero : Fin base) : Accumulator base width terms.length :=
  match terms with
  | [] => ⟨base,.stop,start,by simp⟩
  | t::ts =>
    let p := buildWord (pairWords start t) zero
    have ep : p.finish = base + 11*width := p.size.trans (by rw [pairWordsSize])
    have up : base ≤ p.finish := by omega
    let next : WidthWord p.finish width := ⟨p.sum,p.count.trans (pairWordsSize _ _)⟩
    let newTerms := ts.map (fun w => w.up up)
    let a := accumulateWords newTerms next (wordUp up zero)
    ⟨a.finish,p.circuit.thenDo a.circuit,a.out,
      by rw [a.size]; simp only [newTerms,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
         omega⟩
termination_by terms.length
decreasing_by simp [newTerms]

theorem accumulateWordsValue (terms : List (WidthWord base width))
    (start : WidthWord base width) (zero : Fin base) (v : Valuation) (hzero : v zero.val = false) :
    let a := accumulateWords terms start zero
    a.out.value (a.circuit.evaluate v) =
      (start.value v + (terms.map (fun w => w.value v)).sum) % 2^width := by
  cases terms with
  | nil =>
    rw [accumulateWords]
    dsimp only
    have h := Word.valueBound (readWord v start.ids)
    rw [show (readWord v start.ids).length = width by simp [readWord,start.length]] at h
    simp [Circuit.evaluate,WidthWord.value,Nat.mod_eq_of_lt h]
  | cons t ts =>
    rw [accumulateWords]
    dsimp only
    let p := buildWord (pairWords start t) zero
    have ep : p.finish = base + 11*width := p.size.trans (by rw [pairWordsSize])
    have up : base ≤ p.finish := by omega
    let next : WidthWord p.finish width := ⟨p.sum,p.count.trans (pairWordsSize _ _)⟩
    let newTerms := ts.map (fun w => w.up up)
    let pv := p.circuit.evaluate v
    let a := accumulateWords newTerms next (wordUp up zero)
    change a.out.value ((p.circuit.thenDo a.circuit).evaluate v) = _
    rw [Circuit.evaluateThen]
    have h : pv (wordUp up zero).val = false :=
      (p.circuit.evaluateBelow _ zero.isLt).trans hzero
    have ih := accumulateWordsValue newTerms next (wordUp up zero) pv h
    dsimp only at ih
    rw [ih]
    have map : newTerms.map (fun w => w.value pv) = ts.map (fun w => w.value v) := by
      simp only [newTerms,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro w _
      exact w.valueBelow p.circuit up v
    have e : next.value pv = (start.value v + t.value v) % 2^width :=
      buildWordMod start t zero v hzero
    rw [map,e]
    change ((start.value v + t.value v) % 2^width + _) % 2^width = _
    rw [Nat.mod_add_mod]
    simp [Nat.add_assoc]
termination_by terms.length
decreasing_by simp [newTerms]

/-- An arena already contains one hit bit per projected flat. This
    deterministic arithmetic suffix turns those bits into their count. -/
def countFromHits (width : Nat) (zero : Fin base) (hits : List (Nat × Fin base)) :
    Accumulator base width hits.length :=
  let weighted : List (WidthWord base width) := hits.map (fun (s,h) =>
    hitWord width s zero h)
  let init : WidthWord base width := ⟨List.replicate width zero,by simp⟩
  { accumulateWords weighted init zero with
    size := by rw [(accumulateWords weighted init zero).size]; simp [weighted] }

theorem countFromHitsValue (width : Nat) (zero : Fin base) (hits : List (Nat × Fin base))
    (v : Valuation) (hzero : v zero.val = false) (small : ∀ i ∈ hits, i.1 < width) :
    let a := countFromHits width zero hits
    a.out.value (a.circuit.evaluate v) =
      ((hits.map (fun (s,h) => 2^s * digit (v h.val))).sum) % 2^width := by
  dsimp only [countFromHits]
  rw [accumulateWordsValue _ _ _ _ hzero]
  change (Word.value (readWord v (List.replicate width zero)) + _) % 2^width = _
  have init : Word.value (readWord v (List.replicate width zero)) = 0 := by
    simp [readWord,hzero,valueReplicateFalse]
  rw [init, Nat.zero_add]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  rcases x with ⟨s,h⟩
  exact weightedWordValue width s zero h v hzero (small _ hx)

theorem countFromHitsNoWrap (width : Nat) (zero : Fin base) (hits : List (Nat × Fin base))
    (v : Valuation) (hzero : v zero.val = false) (small : ∀ i ∈ hits, i.1 < width)
    (bounded : (hits.map (fun (s,h) => 2^s * digit (v h.val))).sum < 2^width) :
    let a := countFromHits width zero hits
    a.out.value (a.circuit.evaluate v) = (hits.map (fun (s,h) => 2^s * digit (v h.val))).sum := by
  simpa [Nat.mod_eq_of_lt bounded] using countFromHitsValue width zero hits v hzero small

theorem sharedHitWordRegression :
    let a := countFromHits 3 (0 : Fin 3) [(0,1),(1,2),(1,1)]
    a.finish = 102 ∧ a.out.value (a.circuit.evaluate (fun i => i == 1)) = 3 := by
  dsimp only
  constructor
  · exact (countFromHits 3 0 [(0,1),(1,2),(1,1)]).size
  · exact countFromHitsNoWrap 3 0 [(0,1),(1,2),(1,1)] (fun i => i == 1) rfl
      (by simp) (by decide)

end HittingXor.ER
