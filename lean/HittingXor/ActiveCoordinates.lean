import HittingXor.PrefixStages
import HittingXor.Circuit
import HittingXor.AffineCertificate

namespace HittingXor.Affine

def selectActive : List Bool → List α → List α
  | b::bs, x::xs => if b then x::selectActive bs xs else selectActive bs xs
  | _, _ => []

/-- Dropped source columns really have zero coefficient; an absent
    coefficient was padded with zero before the check. -/
inductive Droppable : List Bool → List Bool → Prop
  | nil : Droppable [] []
  | keep (b : Bool) : Droppable ms bs → Droppable (true::ms) (b::bs)
  | drop : Droppable ms bs → Droppable (false::ms) (false::bs)

theorem Droppable.dotSelect (p : Droppable mask coeff) (x : List Bool)
    (size : x.length = mask.length) :
    dot (selectActive mask coeff) (selectActive mask x) = dot coeff x := by
  induction p generalizing x with
  | nil => rfl
  | keep b _ ih =>
    cases x with
    | nil => simp at size
    | cons v rest => simp [selectActive,dot,ih rest (by simpa using size)]
  | drop _ ih =>
    cases x with
    | nil => simp at size
    | cons v rest => simp [selectActive,dot,bx,ih rest (by simpa using size)]

theorem selectActiveMap (ids : List Nat) (live : Nat → Bool) (v : Nat → α) :
    selectActive (ids.map live) (ids.map v) = (ids.filter live).map v := by
  induction ids with
  | nil => rfl
  | cons n ns ih =>
    cases h : live n <;> simp [selectActive,h,ih]

theorem markDroppable (ids : List Nat) (live coeff : Nat → Bool)
    (zero : ∀ j ∈ ids, live j = false → coeff j = false) :
    Droppable (ids.map live) (ids.map coeff) := by
  induction ids with
  | nil => exact .nil
  | cons j js ih =>
    have sub := ih (fun i h => zero i (List.mem_cons_of_mem _ h))
    cases on : live j
    · have v := zero j (List.mem_cons_self ..) on
      simpa only [List.map_cons,on,v] using Droppable.drop sub
    · simpa only [List.map_cons,on] using Droppable.keep (coeff j) sub

theorem padCoeffsIndices (n : Nat) (bs : List Bool) :
    padCoeffs n bs = (List.range n).map (fun i => bs[i]?.getD false) := by
  have h : padCoeffs n bs = List.ofFn (fun i : Fin n => bs[i.val]?.getD false) := by
    induction n generalizing bs with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ]
      cases bs <;> simp [padCoeffs,ih] <;> rfl
  rw [h]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_ofFn]

def activeIds (n : Nat) (live : Nat → Bool) : List Nat := (List.range n).filter live

def activeRow (n : Nat) (live : Nat → Bool) (e : Equation) : Equation :=
  ⟨(activeIds n live).map (fun i => e.bits[i]?.getD false),e.rhs⟩

theorem activeRowEval (n : Nat) (live : Nat → Bool) (e : Equation) (v : ER.Valuation)
    (zero : ∀ i, i < n → live i = false → e.bits[i]?.getD false = false) :
    ok (activeRow n live e) ((activeIds n live).map v) = ok e (valWord n v) := by
  have full : (List.range n).map v = valWord n v := by
    apply List.ext_getElem (by simp [valWord])
    intro i hi hj
    simp [valWord,List.getElem_ofFn]
  have can := markDroppable (List.range n) live (fun i => e.bits[i]?.getD false)
    (fun i h b => zero i (List.mem_range.mp h) b)
  have numeric := can.dotSelect ((List.range n).map v) (by simp)
  rw [selectActiveMap,selectActiveMap,← padCoeffsIndices,full] at numeric
  have w : (valWord n v).length = n := by simp [valWord]
  have pd : dot (padCoeffs n e.bits) (valWord n v) = dot e.bits (valWord n v) := by
    simpa only [w] using padCoeffsDot e.bits (valWord n v)
  rw [pd] at numeric
  simp [ok,deficit,activeRow,activeIds,numeric]

theorem activeSystemEval (n : Nat) (live : Nat → Bool) (rows : System) (v : ER.Valuation)
    (zero : ∀ e ∈ rows, ∀ i, i < n → live i = false → e.bits[i]?.getD false = false) :
    holds (rows.map (activeRow n live)) ((activeIds n live).map v) = holds rows (valWord n v) := by
  induction rows with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,holds,List.all_cons] at *
    have head := activeRowEval n live e v (zero e (List.mem_cons_self ..))
    have tail := ih (fun e h => zero e (List.mem_cons_of_mem _ h))
    rw [head,tail]

end HittingXor.Affine

namespace HittingXor.Affine

def rawIndex : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, j => if i = j then 0 else rawIndex is j + 1

theorem rawIndex_lt {ids : List Nat} {i : Nat} (h : i ∈ ids) : rawIndex ids i < ids.length := by
  induction ids with
  | nil => simp at h
  | cons j js ih =>
    by_cases e : j = i
    · simp [rawIndex,e]
    · have t := ih (by simpa [Ne.symm e] using h)
      simpa [rawIndex,e] using Nat.succ_lt_succ t

theorem rawIndex_get {ids : List Nat} (unique : ids.Nodup) (j : Nat) (b : j < ids.length) :
    rawIndex ids ids[j] = j := by
  induction ids generalizing j with
  | nil => simp at b
  | cons i is ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp unique
    cases j with
    | zero => simp [rawIndex]
    | succ j =>
      have bj : j < is.length := by simpa using b
      have ne : i ≠ is[j] := fun e => hn (e ▸ List.getElem_mem bj)
      simp [rawIndex,ne,ih ht j bj]

theorem rankWord (ids : List Nat) (unique : ids.Nodup) (v : ER.Valuation) :
    ids.map (fun j => v (rawIndex ids j)) = valWord ids.length v := by
  apply List.ext_getElem (by simp [valWord])
  intro i hi hj
  simp only [List.getElem_map,valWord,List.getElem_ofFn]
  rw [rawIndex_get unique i (by simpa using hi)]

theorem valWordOfList (x : List Bool) (n : Nat) (b : x.length = n) :
    valWord n (fun i => x[i]?.getD false) = x := by
  apply List.ext_getElem (by simp [valWord,b])
  intro i hi hj
  simp [valWord,List.getElem_ofFn,List.getElem?_eq_getElem hj]

def rankLit (ids : List Nat) (l : ER.Lit) : ER.Lit := (rawIndex ids l.1,l.2)

theorem rankSatisfied (ids : List Nat) (v : ER.Valuation) (c : ER.Clause) :
    ER.satisfies v (c.map (rankLit ids)) ↔ ER.satisfies (fun i => v (rawIndex ids i)) c := by
  constructor
  · rintro ⟨l,hm,hv⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ⟨p,hp,hv⟩
  · rintro ⟨l,hm,hv⟩
    exact ⟨rankLit ids l,List.mem_map.mpr ⟨l,hm,rfl⟩,hv⟩

theorem rankSystem (n : Nat) (live : Nat → Bool) (rows : System) (v : ER.Valuation)
    (zero : ∀ e ∈ rows, ∀ i, i < n → live i = false → e.bits[i]?.getD false = false) :
    holds (rows.map (activeRow n live)) (valWord (activeIds n live).length v) =
      holds rows (valWord n (fun j => v (rawIndex (activeIds n live) j))) := by
  have nodup : (activeIds n live).Nodup := (List.filter_sublist _).nodup (List.nodup_range n)
  rw [← rankWord _ nodup v]
  exact activeSystemEval n live rows _ zero

end HittingXor.Affine

namespace HittingXor.Affine

/-- Renaming live input coordinates preserves the ordinary certificate fields, including volume. -/
def rankCertificate {n : Nat} {f : ER.Cnf} (π : Certificate n f) (live : Nat → Bool)
    (zero : ∀ a ∈ π.flats, ∀ e ∈ a, ∀ i, i < n → live i = false →
      e.bits[i]?.getD false = false) :
    Certificate (activeIds n live).length (f.map (fun c => c.map (rankLit (activeIds n live)))) := by
  let ids := activeIds n live
  let project : System → System := List.map (activeRow n live)
  have agree (rows : System) (hm : rows ∈ π.flats) (v : ER.Valuation) :
      holds (project rows) (valWord ids.length v) =
        holds rows (valWord n (fun j => v (rawIndex ids j))) := rankSystem n live rows v (zero rows hm)
  refine ⟨π.flats.map project,?_,?_,?_⟩
  · rw [List.pairwise_map]
    refine π.disjoint.imp_of_mem ?_
    intro a b ma mb apart x len hx
    let v : ER.Valuation := fun i => x[i]?.getD false
    have word : valWord ids.length v = x := valWordOfList x ids.length len
    rw [← word,agree a ma] at hx
    rw [← word,agree b mb]
    exact apart _ (by simp [valWord]) hx
  · intro a ha
    obtain ⟨rows,hm,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,hc,link⟩ := π.links rows hm
    refine ⟨c.map (rankLit ids),List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    intro ρ h good
    rw [agree rows hm] at h
    exact link _ h ((rankSatisfied ids ρ c).mp good)
  · apply fullVolumeFromPointwise
    intro x len
    let v : ER.Valuation := fun i => x[i]?.getD false
    rw [← valWordOfList x ids.length len]
    change hits (π.flats.map project) (valWord ids.length v) = 1
    have hh : hits (π.flats.map project) (valWord ids.length v) =
        hits π.flats (valWord n (fun j => v (rawIndex ids j))) := by
      unfold hits
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro rows hm
      simp only [Function.comp_apply,agree rows hm]
    rw [hh]
    exact covers π _ (by simp [valWord])

end HittingXor.Affine

namespace HittingXor.Affine

theorem distinctSubsetLength {xs ys : List Nat} (unique : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
    have m : x ∈ ys := sub (List.mem_cons_self ..)
    have s : xs ⊆ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (sub (List.mem_cons_of_mem _ hy))
    have b := ih uniq s
    rw [List.length_erase_of_mem m] at b
    have positive : 0 < ys.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

def coefficientNames (e : Equation) : List Nat :=
  (List.range e.bits.length).filter (fun i => e.bits[i]?.getD false)

def namedOccurrences (f : ER.Cnf) (flats : List System) : List Nat :=
  (f.flatMap (fun c => c.map Prod.fst)) ++
    (flats.flatMap (fun a => a.flatMap coefficientNames))

def namedLive (f : ER.Cnf) (flats : List System) (i : Nat) : Bool :=
  (namedOccurrences f flats).contains i

theorem namedZero {f : ER.Cnf} {flats : List System} {a : System} (ha : a ∈ flats)
    {e : Equation} (he : e ∈ a) (i : Nat) (b : namedLive f flats i = false) :
    e.bits[i]?.getD false = false := by
  cases c : e.bits[i]?.getD false
  · rfl
  · have ib : i < e.bits.length := by
      by_cases h : i < e.bits.length
      · exact h
      ·
        simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at c
    have membership : i ∈ namedOccurrences f flats := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨e,he,List.mem_filter.mpr ⟨List.mem_range.mpr ib,c⟩⟩⟩
    simp [namedLive,membership] at b

theorem namedWidth {n : Nat} {f : ER.Cnf} {flats : List System} :
    (activeIds n (namedLive f flats)).length ≤ (namedOccurrences f flats).length := by
  apply distinctSubsetLength ((List.filter_sublist _).nodup (List.nodup_range n))
  intro i hi
  simpa [namedLive] using (List.mem_filter.mp hi).2

theorem namedLiteral {n : Nat} {f : ER.Cnf} {flats : List System}
    (b : ER.Bounded n f) {c : ER.Clause} (hc : c ∈ f) {l : ER.Lit} (hl : l ∈ c) :
    l.1 ∈ activeIds n (namedLive f flats) := by
  have m : l.1 ∈ namedOccurrences f flats := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (b c hc l hl), by simp [namedLive,m]⟩

def rankNamedCertificate {n : Nat} {f : ER.Cnf} (π : Certificate n f) :=
  rankCertificate π (namedLive f π.flats) (fun _ ha _ he i _ b => namedZero ha he i b)

theorem rankedNamedBounded {n : Nat} {f : ER.Cnf} (π : Certificate n f) (b : ER.Bounded n f) :
    ER.Bounded (activeIds n (namedLive f π.flats)).length
      (f.map (fun c => c.map (rankLit (activeIds n (namedLive f π.flats))))) := by
  intro c hc l hl
  obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
  exact rawIndex_lt (namedLiteral b hc₀ hl₀)

end HittingXor.Affine

namespace HittingXor.Affine

/-- Decode compact names by a dictionary, with a separate range for extensions. -/
def expandName (n : Nat) (ids : List Nat) (i : Nat) : Nat :=
  ids[i]?.getD (n+(i-ids.length))

theorem expandName_get {n : Nat} {ids : List Nat} {i : Nat} (b : i < ids.length) :
    expandName n ids i = ids[i] := by simp [expandName,List.getElem?_eq_getElem b]

theorem expandRank {n : Nat} {ids : List Nat} (unique : ids.Nodup) {x : Nat} (h : x ∈ ids) :
    expandName n ids (rawIndex ids x) = x := by
  obtain ⟨i,b,eq⟩ := List.mem_iff_getElem.mp h
  rw [← eq,rawIndex_get unique i b,expandName_get b]

theorem expandInjective {n : Nat} {ids : List Nat} (unique : ids.Nodup)
    (below : ∀ i ∈ ids, i < n) {i j : Nat}
    (eq : expandName n ids i = expandName n ids j) : i = j := by
  by_cases bi : i < ids.length <;> by_cases bj : j < ids.length
  · rw [expandName_get bi,expandName_get bj] at eq
    have t := congrArg (rawIndex ids) eq
    simpa only [rawIndex_get unique i bi,rawIndex_get unique j bj] using t
  · rw [expandName_get bi] at eq
    simp [expandName,List.getElem?_eq_none (Nat.le_of_not_gt bj)] at eq
    have b := below _ (List.getElem_mem bi)
    omega
  · rw [expandName_get bj] at eq
    simp [expandName,List.getElem?_eq_none (Nat.le_of_not_gt bi)] at eq
    have b := below _ (List.getElem_mem bj)
    omega
  · simp [expandName,List.getElem?_eq_none (Nat.le_of_not_gt bi),
      List.getElem?_eq_none (Nat.le_of_not_gt bj)] at eq
    omega

end HittingXor.Affine

namespace HittingXor.ER

def renameLit (p : Nat → Nat) (l : Lit) : Lit := (p l.1,l.2)

def renameCnf (p : Nat → Nat) (f : Cnf) : Cnf := f.map (fun c => c.map (renameLit p))

private theorem renameMem {p : Nat → Nat} {f : Cnf} {c : Clause} (h : c ∈ f) :
    c.map (renameLit p) ∈ renameCnf p f := List.mem_map.mpr ⟨c,h,rfl⟩

private theorem renameFresh {p : Nat → Nat} {f : Cnf} {v : Nat}
    (inject : ∀ {i j : Nat}, p i = p j → i = j) (h : fresh v f) : fresh (p v) (renameCnf p f) := by
  intro c hc l hl eq
  obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
  exact h _ hc₀ _ hl₀ (inject eq)

/-- Injective renaming transports every original and extension literal of an ER proof. -/
def Refutation.rename {p : Nat → Nat} (inject : ∀ {i j : Nat}, p i = p j → i = j)
    {f : Cnf} (r : Refutation f) : Refutation (renameCnf p f) :=
  match r with
  | .done h => .done (renameMem h)
  | .resolve ha hb tail => .resolve (renameMem ha) (renameMem hb)
      (by simpa only [renameCnf, List.map_cons, List.map_append] using tail.rename inject)
  | .weaken ha incl tail => .weaken (renameMem ha)
      (fun _ m => by
        obtain ⟨l,h,rfl⟩ := List.mem_map.mp m
        exact List.mem_map.mpr ⟨l,incl l h,rfl⟩) (tail.rename inject)
  | @Refutation.gate _ v a b fr ha hb tail => .gate (a := renameLit p a) (b := renameLit p b) (renameFresh inject fr)
      (fun eq => ha (inject eq)) (fun eq => hb (inject eq))
      (by simpa only [renameCnf,List.map_append,List.map_cons,List.map_nil,ext,flip,renameLit]
          using tail.rename inject)
  | .truth fr tail => .truth (renameFresh inject fr) (tail.rename inject)

end HittingXor.ER

namespace HittingXor.Affine

theorem expandRankedCnf {n : Nat} {f : ER.Cnf} {flats : List System} (b : ER.Bounded n f) :
    let ids := activeIds n (namedLive f flats)
    ER.renameCnf (expandName n ids) (f.map (fun c => c.map (rankLit ids))) = f := by
  intro ids
  have uniq : ids.Nodup := (List.filter_sublist _).nodup (List.nodup_range n)
  unfold ER.renameCnf
  rw [List.map_map]
  calc
    _ = f.map id := by
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp_apply,List.map_map,id_eq]
      calc
        _ = c.map id := by
          apply List.map_congr_left
          intro l hl
          have m : l.1 ∈ ids := namedLiteral b hc hl
          simp [ER.renameLit,rankLit,expandRank uniq m]
        _ = c := List.map_id' _
    _ = f := List.map_id' _

end HittingXor.Affine
