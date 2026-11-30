import HittingXor.PrefixWords
import HittingXor.PrefixStages
import HittingXor.CanonicalHits
import HittingXor.TraceArena

namespace HittingXor.ER

/-- The concrete conjunction and its row paths, indexed by source equation
    order. The interval bounds newly introduced parity gates. -/
structure RowMask (f : Cnf) (lo hi : Nat) (ws : List Nat) (rs : Affine.System)
    (truth zeroId hit : Nat) : Prop where
  lines : ∃ ids : Fin rs.length → Nat,
    (∀ i, ids i < hi) ∧
    (∀ i, ParityLaneScan f lo hi (rowSeed truth zeroId rs[i.val])
      (rowCoordinates ws rs[i.val]) (ids i)) ∧
    RowAndDefined f truth (List.ofFn ids) hit ∧
    (∀ i, [(hit,false),(ids i,false)] ∈ f)

theorem RowMask.transport (r : RowMask f lo hi ws rs truth zero hit)
    (keep : ∀ c ∈ f, c ∈ g) (low : lo' ≤ lo) (high : hi ≤ hi') :
    RowMask g lo' hi' ws rs truth zero hit := by
  obtain ⟨ids,range,scans,defn,proj⟩ := r.lines
  exact ⟨⟨ids,fun i => Nat.lt_of_lt_of_le (range i) high,
    fun i => (scans i).transport keep low high,defn.mono keep,fun i => keep _ (proj i)⟩⟩

set_option maxRecDepth 1024 in
/-- Compile a family of affine tests onto actual addressed row and hit
    wires, using existing shared truth and false units. Padding is only
    for addressing; no padded row is inserted in the hit conjunction. -/
theorem emitStageMasks (ws : List Nat) (flats : List Affine.System)
    (small : ∀ j ∈ ws, j < base) (truth zero : Fin base) (hf : Bounded base f) :
    let cap := rectangleCap flats
    let r := flats.length*cap
    ∃ m, ∃ p : Circuit base m, ∃ lanes : Wiring (r+0*(r+1)) m,
      ∃ hits : Wiring flats.length m,
      base ≤ m ∧ m ≤ base+ws.length*(5*r)+r ∧
      (∀ v, v truth.val = true → v zero.val = false →
        (∀ i, p.evaluate v (lanes (sharedTerm 0 i)).val =
          Affine.deficit (rectangleRows flats i) (ws.map v)) ∧
        (∀ j, p.evaluate v (hits j).val = Affine.holds flats[j.val] (ws.map v))) ∧
      ∃ g, ∃ t : Trace (p.output f) g,
        Bounded m g ∧ t.cost ≤ flats.length*(cap*(cap+1)) ∧
        (∀ j i, i ∈ rectangleGroup flats j →
          [((hits j).val,false),((lanes (sharedTerm 0 i)).val,false)] ∈ g) ∧
        (∀ j : Fin flats.length,
          RowMask g base m ws flats[j.val] truth.val zero.val (hits j).val) := by
  dsimp only
  let cap := rectangleCap flats
  let r := flats.length*cap
  let rows := rectangleRows flats
  let choose : Fin 0 → Fin r → Bool := fun i => i.elim0
  let xs := multiCoords ws rows choose
  let bits := multiBits choose (fun i => (rows i).rhs)
  let seed : Wiring (r+0*(r+1)) base := fun i => if bits i then truth else zero
  have hx (x : SharedCoordinate (r+0*(r+1))) (h : x ∈ xs) : x.1 < base := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    simp only [xs,multiCoords,List.getElem_ofFn]
    exact small _ (List.getElem_mem _)
  obtain ⟨mid,p,next,sz,ev,frames,g,t,_,tc⟩ :=
    emitSharedParity (f := f) xs hx seed [] (by simp) (by simp)
  have ge : base ≤ mid := by omega
  let terms : Fin flats.length → List (Fin mid) := fun i =>
    (rectangleGroup flats i).map (fun j => next (sharedTerm 0 j))
  have bound (i : Fin flats.length) : (terms i).length ≤ cap := by
    simp only [terms,List.length_map,rectangleGroup,List.length_ofFn]
    exact rectangleCapBound _ _ (List.getElem_mem _)
  obtain ⟨m,q,hits,up,bs,hh,out,u,defs,pr,uc⟩ :=
    emitHitFamilyDefined (f := p.output f) terms (wordUp ge truth) cap bound
  let all := p.thenDo q
  let lanes : Wiring (r+0*(r+1)) m := fun i => wordUp up (next i)
  have rew : all.output f = q.output (p.output f) := p.outputThen q f
  obtain ⟨out',vtr,range,vc,keep⟩ := u.keepArena ((rew ▸ all.outputBound hf))
  have lastBound (j : Fin flats.length) (i : Fin r) (hi : i ∈ rectangleGroup flats j) :
      [((hits j).val,false),((lanes (sharedTerm 0 i)).val,false)] ∈ out' := by
    apply keep _ (pr j _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (hits j).isLt
    · exact (lanes (sharedTerm 0 i)).isLt
  refine ⟨m,all,lanes,hits,by omega,?_,?_,out',rew.symm ▸ vtr,range,?_,lastBound,?_⟩
  · have count : xs.length = ws.length := by simp [xs,multiCoords]
    rw [count,Nat.zero_mul,Nat.add_zero] at sz
    change m ≤ base+ws.length*(5*(flats.length * rectangleCap flats))+flats.length*cap
    omega
  · intro v hOne hZero
    have term (i : Fin r) : p.evaluate v (next (sharedTerm 0 i)).val =
        Affine.deficit (rows i) (ws.map v) := by
      rw [ev,multiTermScan]
      have b : v (seed (sharedTerm 0 i)).val = (rows i).rhs := by
        simp only [seed,bits,multiBitsTerm]
        cases e : (rows i).rhs <;> simp [e,hOne,hZero]
      rw [b]
      unfold Affine.deficit Affine.bx
      cases a : (rows i).rhs <;> cases b : Affine.dot (rows i).bits (ws.map v) <;> rfl
    rw [show all.evaluate v = q.evaluate (p.evaluate v) from p.evaluateThen q v]
    constructor
    · intro i
      change q.evaluate (p.evaluate v) (next (sharedTerm 0 i)).val = _
      rw [q.evaluateBelow _ (next (sharedTerm 0 i)).isLt,term]
    · intro j
      rw [hh]
      have e : p.evaluate v (wordUp ge truth).val = true :=
        (p.evaluateBelow _ truth.isLt).trans hOne
      rw [e,Bool.true_and]
      rw [← rectangleSource flats j]
      unfold terms addressedFlat Affine.holds
      simp only [List.all_map]
      congr 1
      funext i
      change (!(p.evaluate v (next (sharedTerm 0 i)).val)) = Affine.ok (rows i) (ws.map v)
      rw [term]
      rfl
  · have e {x y z : Cnf} (h : x = y) (t : Trace y z) :
        (h.symm ▸ t : Trace x z).cost = t.cost := by cases h; rfl
    rw [e rew vtr,vc]
    exact uc

  · intro j
    let selected : Affine.System := flats[j.val]'j.isLt
    let id (i : Fin selected.length) := (next (sharedTerm 0 (flatRowIndex flats j i))).val
    have used (i : Fin selected.length) : id i < mid := (next _).isLt
    have mdef (a : Clause) (ha : a ∈ p.output []) : a ∈ out' := by
      have keepP : a ∈ p.output f := p.outputMonotone (fun _ h => by simp at h) a ha
      apply keep _ (u.keep _ (q.keep _ _ keepP))
      have bnd := p.outputBound (f := []) (by simp [Bounded])
      exact fun l hl => Nat.lt_of_lt_of_le (bnd a ha l hl) up
    refine ⟨⟨id,fun i => Nat.lt_of_lt_of_le (used i) up,?_,?_,?_⟩⟩
    · intro i
      let r := flatRowIndex flats j i
      have h := frames (sharedTerm 0 r)
      rw [show ((xs.map fun x => (x.1,x.2 (sharedTerm 0 r)))) = rowCoordinates ws (rows r) from
        multiCoordsForRow ws rows choose r] at h
      have e : (seed (sharedTerm 0 r)).val = rowSeed truth.val zero.val (rows r) := by
        simp only [seed,bits,multiBitsTerm,rowSeed]
        cases (rows r).rhs <;> rfl
      rw [e,show rows r = selected[i.val]'i.isLt from rectangleRead flats j i] at h
      exact h.transport mdef (Nat.le_refl _) up
    · have eq : (terms j).map Fin.val = List.ofFn id := by
        apply List.ext_getElem (by simp [terms,rectangleGroup,selected])
        intro i a b
        simp [terms,rectangleGroup,id,List.getElem_ofFn]
      rw [← eq]
      exact (defs j).keepArena keep (fun x hx => by
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx; exact Nat.lt_of_lt_of_le w.isLt up) (hits j).isLt
    · intro i
      exact lastBound j _ (List.mem_iff_getElem.mpr ⟨i.val,by simpa only [rectangleGroup,List.length_ofFn] using i.isLt,
        by simp [rectangleGroup,List.getElem_ofFn]⟩)

private theorem tallyUpper {α : Type} (f : α → Bool) (xs : List α) :
    Affine.tally f xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have b := Word.digitBound (f a)
    simp only [Affine.tally,List.length_cons]
    omega

private theorem sumUpper {α : Type} (f : α → Nat) (xs : List α) (cap : Nat)
    (h : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have b := h a (by simp)
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Physical prefix-count circuit for any fixed layer. Produces an
    arena-local proof and exact unsigned count, not just the count formula.
    The caller chooses one common sufficiently large width across levels. -/
theorem emitCountStage (ws : List Nat) (flats : List Affine.System) (unknown width : Nat)
    (safe : unknown < width) (capValue : flats.length*2^unknown < 2^width)
    (small : ∀ j ∈ ws, j < base) (truth zero : Fin base) (hf : Bounded base f) :
    let plans := flats.map (Affine.stagePlan (ws.length+unknown) unknown)
    let projected := plans.map Affine.Summary.rows
    let r := projected.length * rectangleCap projected
    ∃ m, ∃ p : Circuit base m, ∃ hits : Wiring flats.length m,
      ∃ count : WidthWord m width, ∃ g, ∃ e : Emission f g,
      m ≤ base+ws.length*(5*r)+r+flats.length*(11*width) ∧
      e.cost ≤ ws.length*(5*r)+r+flats.length*(11*width)+
        projected.length*(rectangleCap projected*(rectangleCap projected+1)) ∧
      Bounded m g ∧
      (∀ v, v truth.val = true → v zero.val = false →
        (∀ j : Fin flats.length, p.evaluate v (hits j).val =
          Affine.holds (Affine.stagePlan (ws.length+unknown) unknown flats[j.val]).rows
            ((ws.map v).reverse)) ∧
        count.value (p.evaluate v) = (flats.map (fun rows =>
          Affine.tally (fun s => Affine.holds rows (ws.map v ++ s)) (Affine.cube unknown))).sum) := by
  dsimp only
  let plans := flats.map (Affine.stagePlan (ws.length+unknown) unknown)
  let projected := plans.map Affine.Summary.rows
  let r := projected.length * rectangleCap projected
  have nplan : plans.length = flats.length := by simp [plans]
  have nproj : projected.length = flats.length := by simp [projected,nplan]
  have inside (j : Nat) (hj : j ∈ ws.reverse) : j < base :=
    small _ (List.mem_reverse.mp hj)
  obtain ⟨mid,p,_,hits,le,up,sem,g,t,bg,tc,_,_⟩ := emitStageMasks ws.reverse projected
    inside truth zero hf
  let jup (j : Fin flats.length) : Fin projected.length := ⟨j.val,by rw [nproj]; exact j.isLt⟩
  let stage (j : Fin flats.length) := Affine.stagePlan (ws.length+unknown) unknown flats[j.val]
  let terms : List (Nat × Fin mid) := List.ofFn (fun j : Fin flats.length =>
    ((stage j).free,hits (jup j)))
  let a := countFromHits width (wordUp le zero) terms
  have ns : terms.length = flats.length := by simp [terms]
  have aBound : a.finish = mid+flats.length*(11*width) := by
    have h := a.size
    simpa only [ns] using h
  have grow : mid ≤ a.finish := by omega
  let hp : Wiring flats.length a.finish := fun j => wordUp grow (hits (jup j))
  let all := p.thenDo a.circuit
  let branch : Emission (p.output f) g := .batch t .nil
  let em := (p.emit hf).append (branch.append (a.circuit.emit bg))
  have rowEq (j : Fin flats.length) : projected[(jup j).val] = (stage j).rows := by
    simp [projected,plans,jup,stage]
  have L : ws.reverse.length = ws.length := List.length_reverse ws
  rw [L] at up
  refine ⟨a.finish,all,hp,a.out,_,em,?_,?_,a.circuit.outputBound bg,?_⟩
  · change _ ≤ base+ws.length*(5*r)+r+flats.length*(11*width)
    change mid ≤ base+ws.length*(5*r)+r at up
    omega
  · simp only [em,branch,Emission.costAppend,Emission.cost]
    have pCost := p.emitCost hf
    have aCost := a.circuit.emitCost bg
    change (p.emit hf).cost + base = mid at pCost
    change (a.circuit.emit bg).cost + mid = a.finish at aCost
    change (p.emit hf).cost+(t.cost+0+(a.circuit.emit bg).cost) ≤
      ws.length*(5*r)+r+flats.length*(11*width)+projected.length*(rectangleCap projected*(rectangleCap projected+1))
    change mid ≤ base+ws.length*(5*r)+r at up
    omega
  · intro v hOne hZero
    let pv := p.evaluate v
    have hh (j : Fin flats.length) : pv (hits (jup j)).val =
        Affine.holds (stage j).rows ((ws.map v).reverse) := by
      change p.evaluate v (hits (jup j)).val = _
      rw [(sem v hOne hZero).2, rowEq, List.map_reverse]
    rw [show all.evaluate v = a.circuit.evaluate pv from p.evaluateThen _ v]
    constructor
    · intro j
      change a.circuit.evaluate pv (hits (jup j)).val = _
      rw [a.circuit.evaluateBelow _ (hits (jup j)).isLt]
      exact hh j
    · have hz : pv (wordUp le zero).val = false := (p.evaluateBelow _ zero.isLt).trans hZero
      have hs (i : Nat × Fin mid) (hi : i ∈ terms) : i.1 < width := by
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
        unfold terms
        rw [List.getElem_ofFn]
        have b := (Affine.projectionSize unknown
          ⟨0, (flats[j]'(by simpa [ns] using hj)).map (Affine.reverseRow (ws.length+unknown))⟩).2
        change (stage ⟨j,by simpa [ns] using hj⟩).free ≤ 0+unknown at b
        omega
      let expected := fun rows => Affine.tally
        (fun s => Affine.holds rows (ws.map v ++ s)) (Affine.cube unknown)
      have eq : terms.map (fun (s,h) => 2^s * digit (pv h.val)) = flats.map expected := by
        apply List.ext_getElem (by simp [ns])
        intro j hj hk
        have jsmall : j < flats.length := by simpa using hk
        unfold terms
        rw [List.getElem_map,List.getElem_ofFn,List.getElem_map]
        change 2^(stage ⟨j,jsmall⟩).free * digit (pv (hits (jup ⟨j,jsmall⟩)).val) =
          expected flats[j]
        rw [hh]
        simpa [stage,expected] using Affine.stagePlanCount flats[j] (ws.map v) unknown
      have bounded : (terms.map (fun (s,h) => 2^s * digit (pv h.val))).sum < 2^width := by
        rw [eq]
        apply Nat.lt_of_le_of_lt (sumUpper expected flats (2^unknown) _) capValue
        intro rows _
        simpa only [Affine.cubeLength] using
          tallyUpper (fun s => Affine.holds rows (ws.map v ++ s)) (Affine.cube unknown)
      exact (countFromHitsNoWrap width (wordUp le zero) terms pv hz hs bounded).trans
        (congrArg List.sum eq)

/-- A linear-size common comparison width, valid at every level. This
    intentionally uses the simple bound k < 2^k rather than log arithmetic. -/
def stageWordWidth (variables flats : Nat) : Nat := variables+flats+1

theorem stageWordWidthSafe (variables flats unknown : Nat) (h : unknown ≤ variables) :
    unknown < stageWordWidth variables flats ∧
    flats*2^unknown < 2^stageWordWidth variables flats := by
  refine ⟨by unfold stageWordWidth; omega,?_⟩
  have cap := Nat.lt_pow_self (n := flats) (a := 2) (by decide)
  have shift := Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos (a := 2) (by decide) (n := unknown))
  have le : unknown+flats ≤ stageWordWidth variables flats := by unfold stageWordWidth; omega
  have step : 2^(unknown+flats) ≤ 2^stageWordWidth variables flats := Nat.pow_le_pow_right (by decide) le
  rw [Nat.pow_add,Nat.mul_comm] at step
  exact Nat.lt_of_lt_of_le shift step

/-- At the empty prefix, the count circuit on the original certificate
    has the full-cap value. This is a circuit semantics statement, not yet
    a derived ER unit for every count output bit. -/
theorem emitRootCount (cert : Affine.Certificate n f) (truth zero : Fin base)
    (hf : Bounded base f) :
    let k := cert.flats.length
    let width := stageWordWidth n k
    let cap := rectangleCap ((cert.flats.map (Affine.stagePlan n n)).map Affine.Summary.rows)
    ∃ m, ∃ p : Circuit base m, ∃ count : WidthWord m width,
      ∃ g, ∃ e : Emission f g,
      e.cost ≤ k*cap+k*(11*width)+k*(cap*(cap+1)) ∧ Bounded m g ∧
      (∀ v, v truth.val = true → v zero.val = false → count.value (p.evaluate v) = 2^n) := by
  dsimp only
  let k := cert.flats.length
  let width := stageWordWidth n k
  obtain ⟨hs,hc⟩ := stageWordWidthSafe n k n (Nat.le_refl _)
  obtain ⟨m,p,_,count,g,e,_,cost,arena,ev⟩ :=
    emitCountStage [] cert.flats n width hs hc (by simp) truth zero hf
  refine ⟨m,p,count,g,e,?_,arena,?_⟩
  · simpa [k,width] using cost
  · intro v h1 h0
    have out := (ev v h1 h0).2
    simp only [List.map_nil,List.nil_append] at out
    rw [out, ← cert.fullVolume]
    congr 1
    apply List.map_congr_left
    intro rs _
    exact (Affine.countCorrect n rs).symm

end HittingXor.ER
