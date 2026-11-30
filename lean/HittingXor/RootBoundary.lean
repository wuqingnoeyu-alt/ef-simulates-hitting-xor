import HittingXor.CountFamily
import HittingXor.MaskTransport
import HittingXor.CountUnits
namespace HittingXor.ER

private theorem nilScanEq (p : ParityLaneScan f lo hi a [] b) : b = a := by cases p; rfl

theorem RowMask.emptyUnit (m : RowMask f lo hi [] rs truth zeroId hit)
    (one : [(truth,true)] ∈ f) (z : [(zeroId,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(hit,Affine.holds rs [])] ∈ g ∧
      t.cost ≤ 4+12*rs.length := by
  obtain ⟨ids,_,scans,defs,proj⟩ := m.lines
  have seed (i : Fin rs.length) : ids i = rowSeed truth zeroId rs[i.val] := by
    have p := scans i
    have empty : rowCoordinates [] rs[i.val] = [] := by simp [rowCoordinates]
    rw [empty] at p
    exact nilScanEq p
  have ok (e : Affine.Equation) : Affine.ok e [] = !e.rhs := by
    obtain ⟨es,b⟩ := e
    cases b <;> cases es <;> rfl
  rw [Affine.holds]
  cases all : rs.all (fun e => Affine.ok e []) with
  | true =>
    obtain ⟨g,t,unit,tc⟩ := defs.derive [] one (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.getElem_ofFn]
      let idx : Fin rs.length := ⟨i,by simpa using hi⟩
      have rhs := List.all_eq_true.mp all rs[idx.val] (List.getElem_mem idx.isLt)
      rw [ok] at rhs
      have e : rs[idx.val].rhs = false := by cases h : rs[idx.val].rhs <;> simp_all
      change [(ids idx,false)] ∈ f
      rw [seed idx]
      simpa [rowSeed,e] using z)
    simp only [List.length_ofFn,List.length_nil,Nat.mul_zero,Nat.zero_add] at tc
    exact ⟨g,t,unit,by omega⟩
  | false =>
    obtain ⟨e,he,bad⟩ := List.all_eq_false.mp all
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    let idx : Fin rs.length := ⟨i,hi⟩
    rw [ok] at bad
    have rhs : rs[i].rhs = true := by
      cases hb : rs[i].rhs <;> simp_all
    have source : [(ids idx,true)] ∈ f := by
      rw [seed idx]
      simpa [rowSeed,idx,rhs] using one
    obtain ⟨g,t,unit,tc⟩ := orientedResolve (ids idx) [(ids idx,true)]
      [(hit,false),(ids idx,false)] [] [(hit,false)] [(hit,false)] source (proj idx)
      (by simp) (by simp [or_comm]) (by simp)
    exact ⟨g,t,unit,by omega⟩


theorem posAdder.replayColumnUnits (ids : Nat → Nat) (a b c : Bool)
    (p : posAdder.Realized f ids)
    (ha : [(ids 0,a)] ∈ f) (hb : [(ids 1,b)] ∈ f) (hc : [(ids 2,c)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(ids 12,(addBit a b c).1)] ∈ g ∧
      [(ids 13,(addBit a b c).2)] ∈ g ∧ t.cost ≤ 112 := by
  let v : Valuation := fun j => if j = 0 then a else if j = 1 then b else c
  let us : Clause := [(ids 0,a),(ids 1,b),(ids 2,c)]
  let seeds : GateEvaluations f [] us := unitsAsGateEvaluations us (fun u hu => by
    simp [us] at hu
    rcases hu with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc)
  have inputs (j : Nat) (hj : j < 3) : forcedOn [] us (ids j,v j) := by
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [us,forcedOn,v]
  obtain ⟨vs,ev,len,_,out,_⟩ := posAdder.propagateRealized ids v p seeds inputs
  obtain ⟨g,t,unit,tc⟩ := ev.trail.replayUnits
  have h := posAdderBits v
  simp [v] at h
  have bnd := ev.linearBudget
  refine ⟨g,t,?_,?_,?_⟩
  · exact (congrArg Prod.fst h) ▸ unit _ (out 12 (by decide) (by decide))
  · exact (congrArg Prod.snd h) ▸ unit _ (out 13 (by decide) (by decide))
  · have : us.length = 3 := rfl
    omega

def WordUnits (f : Cnf) (ids : List Nat) (bits : List Bool) : Prop :=
  AlignedWires (fun j b => [(j,b)] ∈ f) ids bits

theorem WordUnits.keep (p : WordUnits f xs bs) (keep : ∀ c ∈ f, c ∈ g) :
    WordUnits g xs bs := p.mono (fun _ _ h => keep _ h)

theorem WordUnits.lengthEq (p : WordUnits f xs bs) : xs.length = bs.length := by
  induction p <;> simp_all

theorem RealizedRipple.replayUnits (p : RealizedRipple f seed (xs.zip ys) out carry)
    (a : WordUnits f xs ab) (b : WordUnits f ys bb)
    (h : xs.length = ys.length) (c : [(seed,cin)] ∈ f) :
    ∃ g, ∃ t : Trace f g, WordUnits g out (Word.ripple ab bb cin).1 ∧
      [(carry,(Word.ripple ab bb cin).2)] ∈ g ∧ t.cost ≤ 112 * xs.length := by
  cases a with
  | nil =>
    have hy : ys = [] := (by cases ys <;> simp_all)
    subst ys
    cases b; cases p
    exact ⟨f,.nil,.nil,c,by simp [Trace.cost]⟩
  | @cons x av xs ab left tailA =>
    cases b with
    | nil => simp at h
    | @cons y bv ys bb right tailB =>
      rw [List.zip_cons_cons] at p
      cases p with
      | cons ids gate hx hy hs tail =>
        obtain ⟨mid,t,sum,cout,tc⟩ := posAdder.replayColumnUnits ids av bv cin gate
          (hx.symm ▸ left) (hy.symm ▸ right) (hs.symm ▸ c)
        obtain ⟨g,u,rest,final,uc⟩ := RealizedRipple.replayUnits (tail.mono t.keep)
          (WordUnits.keep tailA t.keep) (WordUnits.keep tailB t.keep) (by simpa using h) cout
        refine ⟨g,t.thenDo u,.cons (u.keep _ sum) rest,final,?_⟩
        rw [Trace.costThen,List.length_cons,Nat.mul_succ]
        omega
termination_by xs.length
decreasing_by simp_wf; simp_all


private theorem rippleValueMod (as bs : List Bool) (same : as.length = bs.length) :
    Word.value (Word.ripple as bs false).1 =
      (Word.value as + Word.value bs) % 2^as.length := by
  have h := Word.rippleExact as bs false same
  have b := Word.valueBound (Word.ripple as bs false).1
  rw [Word.rippleLength _ _ _ same] at b
  have eq := congrArg (fun n => n % 2^as.length) h
  simpa [digit,Nat.mul_comm (2^as.length),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b] using eq

theorem CountRippleFold.replayUnits
    (p : CountRippleFold f lo hi seed xs ini out)
    (data : AlignedWires (WordUnits f) xs bs)
    (input : WordUnits f ini start) (wid : start.length = w)
    (widths : ∀ row ∈ bs, row.length = w) (z : [(seed,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, ∃ bits, WordUnits g out bits ∧ bits.length = w ∧
      Word.value bits = (Word.value start + (bs.map Word.value).sum) % 2^w ∧
      t.cost ≤ 112*w*xs.length := by
  cases data with
  | nil =>
    cases p
    have h := Word.valueBound start
    rw [wid] at h
    exact ⟨f,.nil,start,input,wid,by simp [Nat.mod_eq_of_lt h],by simp [Trace.cost]⟩
  | @cons x b xs bs head tail =>
    cases p with
    | cons adder more =>
      have len : b.length = w := widths _ (List.mem_cons_self ..)
      have wires := (input.lengthEq.trans wid).trans (head.lengthEq.trans len).symm
      obtain ⟨mid,t,output,_,tc⟩ := adder.realized.replayUnits input head wires z
      let r := (Word.ripple start b false).1
      have rwid : r.length = w :=
        (Word.rippleLength _ _ _ (wid.trans len.symm)).trans wid
      obtain ⟨g,u,bits,hb,bl,value,uc⟩ := CountRippleFold.replayUnits (more.mono t.keep)
        (tail.mono (fun _ _ x => x.keep t.keep)) output rwid
        (fun row h => widths row (List.mem_cons_of_mem _ h)) (t.keep _ z)
      have v := rippleValueMod start b (wid.trans len.symm)
      rw [wid] at v
      refine ⟨g,t.thenDo u,bits,hb,bl,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        rw [value,show Word.value r = _ from v,Nat.mod_add_mod,Nat.add_assoc]
      · rw [Trace.costThen,List.length_cons,Nat.mul_succ]
        rw [input.lengthEq,wid] at tc
        omega
termination_by xs.length
decreasing_by
  simp_wf
  subst_vars
  simp


def rootBits (width : Nat) (s : Affine.Summary) : List Bool :=
  (List.replicate s.free false ++ [Affine.holds s.rows []] ++ List.replicate width false).take width

theorem rootBitsLength (w : Nat) (s : Affine.Summary) : (rootBits w s).length = w := by
  simp [rootBits]
  omega

private theorem WordUnits.replicate (n : Nat) (h : [(a,b)] ∈ f) :
    WordUnits f (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons h ih

private theorem WordUnits.append (p : WordUnits f xs bs) (q : WordUnits f ys cs) :
    WordUnits f (xs ++ ys) (bs ++ cs) := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

private theorem WordUnits.take (n : Nat) (p : WordUnits f xs bs) :
    WordUnits f (xs.take n) (bs.take n) := by
  induction p generalizing n with
  | nil => simp; exact .nil
  | cons h _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

theorem SourceCountTerms.replayRootTerms
    (src : SourceCountTerms f [] truth zero ss (ts : List (SourceCountTerm arena width)))
    (one : [(truth,true)] ∈ f) (z : [(zero,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g,
      AlignedWires (WordUnits g) (ts.map (fun x => x.count.parent.raw))
        (ss.map (fun s => rootBits width (Affine.advance s))) ∧
      t.cost ≤ (ss.map (fun s => 4+12*(Affine.advance s).rows.length)).sum := by
  induction src with
  | nil => exact ⟨f,.nil,.nil,by simp [Trace.cost]⟩
  | @cons ss' _ width' ts' s x valid _ ih =>
    obtain ⟨_,pin,_,word,_,_,_,mask,_⟩ := valid
    obtain ⟨mid,p,unit,pc⟩ := mask.emptyUnit one z
    obtain ⟨g,t,rest,tc⟩ := ih
    obtain ⟨out,q,keep,qc⟩ := t.rebase mid p.keep
    have head : WordUnits mid x.count.parent.raw (rootBits width' (Affine.advance s)) := by
      rw [word]
      have h := ((WordUnits.replicate (Affine.advance s).free (p.keep _ z)).append
        (AlignedWires.cons unit AlignedWires.nil)).append (WordUnits.replicate width' (p.keep _ z))
      simpa [hitWord,WidthWord.raw,weightedWord,rootBits,pin] using h.take width'
    refine ⟨out,p.thenDo q,.cons (head.keep q.keep) (rest.mono (fun _ _ h => h.keep keep)),?_⟩
    rw [Trace.costThen,qc,List.map_cons,List.sum_cons]
    omega


private theorem rootBitsVolume (cert : Affine.Certificate n original) (w : Nat) (safe : n < w) :
    (cert.flats.map (fun rs => Word.value (rootBits w (Affine.stagePlan n n rs)))).sum = 2^n := by
  let a : Fin 2 := ⟨0,by decide⟩
  let z : Fin 2 := ⟨1,by decide⟩
  let v : Valuation := fun i => i == a.val
  have ha : v a.val = true := rfl
  have hz : v z.val = false := rfl
  rw [← rootHitVolume cert a z v ha hz]
  congr 1
  simp only [rootHits,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro rs hm
  let s := Affine.stagePlan n n rs
  let hit := if Affine.holds s.rows [] then a else z
  have hb : v hit.val = Affine.holds s.rows [] := by
    cases e : Affine.holds s.rows [] <;> simp [hit,e,ha,hz]
  have fit : s.free < w := by
    have h := rootHitSize n cert.flats a z (s.free,hit) (List.mem_map.mpr ⟨rs,hm,rfl⟩)
    exact Nat.lt_of_le_of_lt h safe
  have e := weightedWordValue w s.free z hit v hz fit
  rw [show readWord v (weightedWord w s.free z hit) = rootBits w s by
    simp [readWord,weightedWord,rootBits,hz,hb]] at e
  exact e

/-- Fix the real root count wires, without allocating a second count circuit.
    The Boolean values come from the ordinary certificate's volume identity. -/
theorem replayCertificateRoot
    (cert : Affine.Certificate (u+1) original)
    {ts : List (SourceCountTerm arena (stageWordWidth (u+1) cert.flats.length))}
    (src : SourceCountTerms f [] truth zero (cert.flats.map (Affine.stagePlan (u+1) u)) ts)
    (p : CountRippleFold f lo hi zero (ts.map fun t => t.count.parent.raw)
      (List.replicate (stageWordWidth (u+1) cert.flats.length) zero) out)
    (one : [(truth,true)] ∈ f) (z : [(zero,false)] ∈ f) :
    let w := stageWordWidth (u+1) cert.flats.length
    ∃ g, ∃ t : Trace f g, WordUnits g out (capacityBits w (u+1)) ∧
      t.cost ≤ (cert.flats.map fun rs => 4+12*(Affine.stagePlan (u+1) (u+1) rs).rows.length).sum
        + 112*w*cert.flats.length := by
  dsimp only
  let w := stageWordWidth (u+1) cert.flats.length
  let bs := cert.flats.map (fun rs => rootBits w (Affine.stagePlan (u+1) (u+1) rs))
  obtain ⟨mid,t,data,tc⟩ := src.replayRootTerms one z
  have data' : AlignedWires (WordUnits mid) (ts.map fun t => t.count.parent.raw) bs := by
    simpa only [bs,List.map_map,Function.comp_def,stagePlanParent] using data
  simp only [List.map_map,Function.comp_def,stagePlanParent] at tc
  obtain ⟨g,r,bits,units,blen,v,rc⟩ := (p.mono t.keep).replayUnits (w := w) data'
    (WordUnits.replicate w (t.keep _ z)) (by simp)
    (fun row member => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
      exact rootBitsLength w _) (t.keep _ z)
  have safe := (stageWordWidthSafe (u+1) cert.flats.length (u+1) (Nat.le_refl _)).1
  have sum : (bs.map Word.value).sum = 2^(u+1) := by
    simpa only [bs,List.map_map,Function.comp_def] using rootBitsVolume cert w safe
  have step : 2^(u+1) < 2^((u+1)+1) := by
    rw [Nat.pow_succ 2 ((u+1))]
    have pos : 0 < 2^(u+1) := Nat.pow_pos (by decide)
    omega
  have limit : 2^(u+1) < 2^w :=
    Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [falseWordValue,Nat.zero_add,sum,Nat.mod_eq_of_lt limit] at v
  have exactBits : bits = capacityBits w (u+1) :=
    valueInjOfLength _ _ (by simpa using blen) (v.trans (capacityBitsValue _ _ safe).symm)
  rw [exactBits] at units
  have l := src.lengthEq
  simp only [List.length_map] at l rc
  refine ⟨g,t.thenDo r,units,?_⟩
  rw [Trace.costThen]
  change t.cost+r.cost ≤ (cert.flats.map fun rs => 4+12*(Affine.stagePlan (u+1) (u+1) rs).rows.length).sum
    + 112*w*cert.flats.length
  rw [l] at rc
  omega

end HittingXor.ER
