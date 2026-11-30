import HittingXor.CanonicalHits
import HittingXor.PrefixStages

namespace HittingXor.ER

def oneCoordinate (n var : Nat) : List Bool := List.ofFn fun i : Fin n => i.val == var

private theorem zeroDot (x : List Bool) :
    Affine.dot (List.ofFn (fun _ : Fin x.length => false)) x = false := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.ofFn_succ]
    simp [Affine.dot,Affine.bx,ih]

theorem oneCoordinateDot (x : List Bool) (i : Fin x.length) :
    Affine.dot (oneCoordinate x.length i.val) x = x[i.val] := by
  induction x with
  | nil => exact i.elim0
  | cons b xs ih =>
    change Fin (xs.length+1) at i
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold oneCoordinate
      rw [List.ofFn_succ]
      change Affine.bx b (Affine.dot (List.ofFn fun _ : Fin xs.length => false) xs) = b
      rw [zeroDot]
      cases b <;> rfl
    · unfold oneCoordinate
      rw [List.ofFn_succ]
      have hh : (fun k : Fin xs.length => k.succ.val == j.succ.val) =
          (fun k : Fin xs.length => k.val == j.val) := by
        funext k
        simp [Fin.val_succ]
      rw [hh]
      change Affine.bx false (Affine.dot (oneCoordinate xs.length j.val) xs) = xs[j.val]
      rw [ih]
      cases xs[j.val] <;> rfl

private theorem allRawCoordinates (n : Nat) (v : Valuation) :
    (List.range n).map v = Affine.valWord n v := by
  unfold Affine.valWord
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

private theorem valWordRecovers (x : List Bool) (n : Nat) (len : x.length = n) :
    Affine.valWord n (fun j => x[j]?.getD false) = x := by
  unfold Affine.valWord
  apply List.ext_getElem (by simp [len])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  change x[i]?.getD false = x[i]
  rw [List.getElem?_eq_getElem h₂]
  rfl

private theorem rangeSingle (n j : Nat) (small : j < n) :
    ((List.range n).filter (fun x => x == j)).length = 1 := by
  have mem : j ∈ List.range n := List.mem_range.mpr small
  have fact (l : List Nat) (nodup : l.Nodup) (mem : j ∈ l) :
      (l.filter (fun x => x == j)).length = 1 := by
    induction l with
    | nil => simp at mem
    | cons a rest ih =>
      by_cases h : a = j
      · subst a
        have notMem := (List.nodup_cons.mp nodup).1
        have empty : rest.filter (fun x => x == j) = [] := by
          cases e : rest.filter (fun x => x == j) with
          | nil => rfl
          | cons x xs =>
            have hx : x ∈ rest.filter (fun x => x == j) := by simp [e]
            have he := (List.mem_filter.mp hx).2
            have eq : x = j := by simpa using he
            exact False.elim (notMem (eq ▸ (List.mem_filter.mp hx).1))
        simp [empty]
      · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
        have eq := ih (List.nodup_cons.mp nodup).2 tail
        simpa [h] using eq
  exact fact _ (List.nodup_range _) mem

private def litRow (n : Nat) (l : Lit) : Affine.Equation := ⟨oneCoordinate n l.1,l.2⟩

private theorem preserveOriginal (e : Emission f g) : ∀ c ∈ f, c ∈ g := by
  induction e with
  | nil => exact fun _ h => h
  | gate _ _ _ _ ih => exact fun c h => ih c (List.mem_append.mpr (Or.inr h))
  | truth _ _ ih => exact fun c h => ih c (List.mem_cons_of_mem _ h)
  | batch t _ ih => exact fun c h => ih c (t.keep c h)

def exclusionBudget (n k cap b jobs M : Nat) : Nat :=
  let rows := (k+b)*cap
  let lanes := rows+jobs*(rows+1)
  let rules := jobs*(rows+2)
  4+(n*(5*lanes)+k*cap)+
    (8*rules+2*b+n*(rules*(128*(35*lanes+21))+b*(8*(35*lanes+18)))+
      k*(cap*(cap+1))+jobs*(25*rows+2))+k*(4*M+1)

private theorem capWithSingletons (a : List Affine.System) (xs : List Affine.Equation) :
    rectangleCap (a ++ xs.map (fun e => [e])) = rectangleCap a := by
  induction a with
  | nil =>
    change rectangleCap (xs.map fun e => [e]) = 1
    induction xs with
    | nil => rfl
    | cons e es ih =>
      change max 1 (rectangleCap (es.map fun e => [e])) = 1
      rw [ih,Nat.max_self]
  | cons x xs ih =>
    change max x.length (rectangleCap (xs ++ (List.map (fun e => [e]) _))) =
      max x.length (rectangleCap xs)
    rw [ih]

def rawCoordinateOrder (n : Nat) (rev : Bool) : List Nat :=
  if rev then (List.range n).reverse else List.range n

def orientRow (n : Nat) (rev : Bool) (r : Affine.Equation) : Affine.Equation :=
  if rev then Affine.reverseRow n r else r

@[simp] theorem rawCoordinateOrderLength (n : Nat) (rev : Bool) :
    (rawCoordinateOrder n rev).length = n := by cases rev <;> simp [rawCoordinateOrder]

private theorem orderBound (n : Nat) (rev : Bool) (j : Nat) (m : j ∈ rawCoordinateOrder n rev) :
    j < n := by cases rev <;> simpa [rawCoordinateOrder] using m

private theorem orderOnce (n : Nat) (rev : Bool) (j : Nat) (small : j < n) :
    ((rawCoordinateOrder n rev).filter (fun x => x == j)).length = 1 := by
  cases rev <;> simpa [rawCoordinateOrder,List.filter_reverse] using rangeSingle n j small

private theorem orientRhs (n : Nat) (rev : Bool) (row : Affine.Equation) :
    (orientRow n rev row).rhs = row.rhs := by cases rev <;> rfl

theorem orientHolds (n : Nat) (rev : Bool) (rows : Affine.System) (v : Valuation) :
    Affine.holds (rows.map (orientRow n rev)) ((rawCoordinateOrder n rev).map v) =
      Affine.holds rows (Affine.valWord n v) := by
  cases rev
  · simp [show orientRow n false = id from rfl,rawCoordinateOrder,allRawCoordinates]
  · have h := Affine.reverseSystemHolds rows (Affine.valWord n v)
    have len : (Affine.valWord n v).length = n := by simp [Affine.valWord]
    simpa [len,orientRow,rawCoordinateOrder,List.map_reverse,allRawCoordinates] using h

private theorem rawOrderRecovers (n : Nat) (rev : Bool) (x : List Bool) (size : x.length = n) :
    ∃ v : Valuation, (rawCoordinateOrder n rev).map v = x := by
  cases rev
  · exact ⟨fun j => x[j]?.getD false,by
      simpa [rawCoordinateOrder,allRawCoordinates] using valWordRecovers x n size⟩
  · let v : Valuation := fun j => x.reverse[j]?.getD false
    have h := congrArg List.reverse (valWordRecovers x.reverse n (by simpa using size))
    exact ⟨v,by simpa [v,rawCoordinateOrder,List.map_reverse,allRawCoordinates] using h⟩

private theorem oneCoordinateMap (n j : Nat) :
    oneCoordinate n j = (List.range n).map (fun i => i == j) := by
  unfold oneCoordinate
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem_ofFn]

private theorem padCoeffsExact (n : Nat) (as : List Bool) (len : as.length = n) :
    Affine.padCoeffs n as = as := by
  induction n generalizing as with
  | zero =>
    cases as with
    | nil => rfl
    | cons a rest => simp at len
  | succ n ih =>
    cases as with
    | nil => simp at len
    | cons a rest =>
      have rt : rest.length = n := by simpa using len
      simp [Affine.padCoeffs,ih rest rt]

private theorem orientLiteralBits (n : Nat) (rev : Bool) (l : Lit) :
    (orientRow n rev (litRow n l)).bits = (rawCoordinateOrder n rev).map (fun j => j == l.1) := by
  cases rev
  · exact oneCoordinateMap n l.1
  · change (Affine.padCoeffs n (oneCoordinate n l.1)).reverse = ((List.range n).reverse.map (fun j => j == l.1))
    rw [padCoeffsExact n _ (by simp [oneCoordinate]),oneCoordinateMap,List.map_reverse]

private theorem originalLiteralHolds (n : Nat) (l : Lit) (small : l.1 < n) (v : Valuation) :
    Affine.holds [litRow n l] (Affine.valWord n v) = (v l.1 == l.2) := by
  have hlen : (Affine.valWord n v).length = n := by simp [Affine.valWord]
  let i : Fin (Affine.valWord n v).length := ⟨l.1,by rw [hlen]; exact small⟩
  have dot : Affine.dot (oneCoordinate n l.1) (Affine.valWord n v) = v l.1 := by
    calc
      _ = Affine.dot (oneCoordinate (Affine.valWord n v).length i.val) (Affine.valWord n v) := by
        rw [show i.val = l.1 from rfl,hlen]
      _ = (Affine.valWord n v)[i.val] := oneCoordinateDot _ i
      _ = v l.1 := by simp [i,Affine.valWord,List.getElem_ofFn]
  cases a : v l.1 <;> cases b : l.2 <;> simp [Affine.holds,Affine.ok,Affine.deficit,litRow,dot,Affine.bx,a,b]

def exclusionArena (n k cap b jobs : Nat) : Nat :=
  let rows := (k+b)*cap
  2+n*(5*(rows+jobs*(rows+1)))+k*cap

/-- From the actual affine certificate and original CNF, emit the
    negative units for linked clauses on the same canonical hit wires
    as the pairwise disjointness clauses. Positive coverage is separate. -/
theorem emitCertificateExclusionsOriented (rev : Bool) (cert : Affine.Certificate n f) (bounded : Bounded n f)
    (M : Nat) (widthBound : ∀ c ∈ f, c.length ≤ M) :
    ∃ b q : Nat, b ≤ cert.flats.length*M ∧ q ≤ cert.flats.length*cert.flats.length+b ∧
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hits : Wiring cert.flats.length m,
      m ≤ n+exclusionArena n cert.flats.length (rectangleCap cert.flats) b q ∧
      (∀ v, v n = true → v (n+1) = false → ∀ i : Fin cert.flats.length,
        p.evaluate v (hits i).val = Affine.holds cert.flats[i.val] (Affine.valWord n v)) ∧
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ [(n,true)] ∈ g ∧ [(n+1,false)] ∈ g ∧
        (∀ i : Fin cert.flats.length, RowMask g (n+2) m (rawCoordinateOrder n rev) (cert.flats[i.val].map (orientRow n rev))
          n (n+1) (hits i).val) ∧
        (∀ i j : Fin cert.flats.length, i.val < j.val →
          [((hits i).val,false),((hits j).val,false)] ∈ g) ∧
        (∀ i, [((hits i).val,false)] ∈ g) ∧
        e.cost ≤ exclusionBudget n cert.flats.length (rectangleCap cert.flats) b q M := by
  classical
  let k := cert.flats.length
  let links := fun i : Fin k => cert.links cert.flats[i.val] (List.getElem_mem i.isLt)
  let src : Fin k → Clause := fun i => Classical.choose (links i)
  have link (i : Fin k) := Classical.choose_spec (links i)
  let lits := (List.ofFn fun i : Fin k => i).flatMap (fun i => (src i).map (fun l => (i,l)))
  let b := lits.length
  let recAt := fun i : Fin b => lits[i.val]
  have bBound : b ≤ k*M := by
    have countList (is : List (Fin k)) :
        (is.flatMap (fun i => (src i).map (fun l => (i,l)))).length ≤ is.length*M := by
      induction is with
      | nil => simp
      | cons i is ih =>
        have w : (src i).length ≤ M := widthBound _ (link i).1
        simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
    simpa [b,lits] using countList (List.ofFn (fun i : Fin k => i))
  have litMem (i : Fin b) : (recAt i).2 ∈ src (recAt i).1 := by
    have m : recAt i ∈ lits := List.getElem_mem i.isLt
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp m
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hj
    rw [← he]
    exact hl
  let all := cert.flats ++ lits.map (fun il => [litRow n il.2])
  let cap := rectangleCap all
  have capEq : cap = rectangleCap cert.flats := by
    change rectangleCap (cert.flats ++ lits.map (fun il => [litRow n il.2])) = _
    simpa [List.map_map,Function.comp_apply] using capWithSingletons cert.flats (lits.map (fun il => litRow n il.2))
  have allLen : all.length = k+b := by simp [all,k,b]
  let r := all.length*cap
  let rowData := orientRow n rev ∘ rectangleRows all
  let flatIx : Fin k → Fin all.length := fun i => Fin.castLE (by simp [k,all]) i
  let atomIx : Fin b → Fin all.length := fun i => ⟨k+i.val,by have := i.isLt; simp [all,k,b] at *⟩
  have fullFlat (i : Fin k) : all[(flatIx i).val] = cert.flats[i.val] :=
    List.getElem_append_left (as := cert.flats) i.isLt
  have fullAtom (i : Fin b) : all[(atomIx i).val] = [litRow n (recAt i).2] := by
    simp only [all,atomIx,k]
    rw [List.getElem_append_right (by omega)]
    simp [List.getElem_map,Nat.add_sub_cancel_left,recAt]
    rfl
  let group : Fin k → List (Fin r) := fun i => rectangleGroup all (flatIx i)
  have groupEq (i : Fin k) : addressedFlat rowData (group i) = cert.flats[i.val].map (orientRow n rev) := by
    rw [← fullFlat i,← rectangleSource all (flatIx i)]
    simp only [addressedFlat,rowData,group,List.map_map]
  let atoms : Fin b → AtomicRow r := fun i =>
    ⟨flatRowIndex all (atomIx i) ⟨0,by simp [fullAtom]⟩,(recAt i).2.1,(recAt i).2.2⟩
  have atomRow (i : Fin b) : rowData (atoms i).row = orientRow n rev (litRow n (recAt i).2) := by
    change orientRow n rev (rectangleRows all (flatRowIndex all (atomIx i) _)) = _
    rw [rectangleRead]
    have e := congrArg (fun l : Affine.System => l[0]?.getD ⟨[],false⟩) (fullAtom i)
    change (all[(atomIx i).val])[0]?.getD ⟨[],false⟩ = litRow n (recAt i).2 at e
    have idx : 0 < all[(atomIx i).val].length := by simp [fullAtom]
    rw [List.getElem?_eq_getElem idx] at e
    exact congrArg (orientRow n rev) e
  have rawBound (i : Fin b) : (atoms i).input < n :=
    bounded _ (link (recAt i).1).1 _ (litMem i)
  let pairs := flatPairs k
  let q0 := pairs.length
  let onPair := fun j : Fin q0 => pairs[j.val]
  let jobs : Fin (q0+b) → Fin k × (Fin k ⊕ Fin b) :=
    Fin.addCases (fun j => ((onPair j).1,.inl (onPair j).2))
      (fun j => ((recAt j).1,.inr j))
  let ws := rawCoordinateOrder n rev
  have wlen : ws.length = n := rawCoordinateOrderLength _ _
  have apart (j : Fin (q0+b)) : Affine.Apart ws.length (addressedFlat rowData (group (jobs j).1))
      (addressedFlat rowData (targetRows group atoms (jobs j).2)) := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [jobs,Fin.addCases_left,targetRows,groupEq]
      intro x len good
      obtain ⟨v,e⟩ := rawOrderRecovers n rev x (len.trans wlen)
      rw [← e,orientHolds] at good ⊢
      have ha := List.pairwise_iff_getElem.mp cert.disjoint
      have hm : onPair i ∈ flatPairs k := List.getElem_mem i.isLt
      have unroll := ha _ _ (onPair i).1.isLt (onPair i).2.isLt ((memFlatPairs _ _).mp hm)
      exact unroll (Affine.valWord n v) (by simp [Affine.valWord]) good
    · intro i
      simp only [jobs,Fin.addCases_right,targetRows,groupEq]
      have atRow : addressedFlat rowData [(atoms i).row] = [litRow n (recAt i).2].map (orientRow n rev) := by
        simp [addressedFlat,atomRow]
      rw [atRow]
      intro x len valid
      obtain ⟨v,e⟩ := rawOrderRecovers n rev x (len.trans wlen)
      rw [← e,orientHolds] at valid ⊢
      rw [originalLiteralHolds n (recAt i).2 (rawBound i)]
      have denied := (link (recAt i).1).2 v valid
      have ne : v (recAt i).2.1 ≠ (recAt i).2.2 := by
        intro h
        exact denied ⟨_,litMem i,h⟩
      simp [ne]
  have atomMask (i : Fin b) (j : Fin ws.length) :
      (rowData (atoms i).row).bits[j.val]?.getD false = (ws[j.val] == (atoms i).input) := by
    have jb : j.val < ((rawCoordinateOrder n rev).map (fun z => z == (recAt i).2.1)).length := by
      rw [List.length_map]
      exact j.isLt
    rw [atomRow,orientLiteralBits,List.getElem?_eq_getElem jb,List.getElem_map]
    rfl
  obtain ⟨m,p,hits,shape,sem,g,e,bg,one,zero,mask,hjobs,ec⟩ :=
    emitCanonicalTargets (f := f) ws rowData group atoms jobs apart
      rawBound (fun i => by simp [atomRow,orientRhs,litRow,atoms]) atomMask
      (fun i => orderOnce n rev _ (rawBound i)) cap (fun i => by
        simp only [group,rectangleGroup,List.length_ofFn]
        exact rectangleCapBound all _ (List.getElem_mem (flatIx i).isLt))
      (orderBound n rev) bounded
  let cs := List.ofFn (fun i : Fin k => [((hits i).val,false)])
  have termJob (i : Fin k) (l : Lit) (hl : l ∈ src i) :
      [((hits i).val,false),flip l] ∈ g := by
    have inLits : (i,l) ∈ lits := List.mem_flatMap.mpr
      ⟨i,List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_ofFn]⟩,
        List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    obtain ⟨d,hd,he⟩ := List.mem_iff_getElem.mp inLits
    let a : Fin b := ⟨d,hd⟩
    have eq : recAt a = (i,l) := he
    have ht := hjobs (Fin.natAdd q0 a)
    simp only [jobs,Fin.addCases_right,targetDenial] at ht
    simpa [atoms,eq,flip] using ht
  have original : ∀ c ∈ f, c ∈ g := by
    -- Every extension and trace preserves the original clauses.
    exact preserveOriginal e
  obtain ⟨out,t,inc,tc⟩ := deriveBatch g cs (4*M+1) (by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_iff_getElem.mp hc
    unfold cs
    rw [List.getElem_ofFn]
    let i : Fin k := ⟨d,by simpa [cs] using hd⟩
    let ls := (src i).map (fun l => [flip l,((hits i).val,false)])
    obtain ⟨g0,t0,h0,tc0⟩ := deriveBatch g ls 1 (by
      intro c hc
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
      let c : Clause := [flip l,((hits i).val,false)]
      let p0 : Trace g (c::g) := .weak (b := c) (termJob i l hl)
        (by intro y hy; simpa [c,or_comm] using hy) .nil
      exact ⟨c::g,p0,List.mem_cons_self ..,Nat.le_refl 1⟩)
    obtain ⟨g',t',h,ht⟩ := rejectLinkedClause (hits i).val (src i)
      (t0.keep _ (original _ (link i).1)) (fun l hl => h0 _ (List.mem_map.mpr ⟨l,hl,rfl⟩))
    refine ⟨g',t0.thenDo t',h,?_⟩
    rw [Trace.costThen]
    have a0 : t0.cost ≤ (src i).length := by simpa [ls] using tc0
    have b0 : (src i).length ≤ M := widthBound _ (link i).1
    omega)
  obtain ⟨final,u,bu,uc,keep⟩ := t.keepArena bg
  have pairBound : q0 ≤ k*k := flatPairsLength k
  refine ⟨b,q0+b,bBound,Nat.add_le_add_right pairBound b,m,p,hits,?_,?_,final,e.append (.batch u .nil),
    bu,u.keep _ one,u.keep _ zero,?_,?_,?_,?_⟩
  · rw [wlen,allLen,capEq] at shape
    simpa [exclusionArena,Nat.add_assoc,k,show rectangleCap all = rectangleCap cert.flats from capEq] using shape
  · intro v one zero i
    rw [sem v one zero i,groupEq,orientHolds]
  · intro i
    have h := (mask i).transport u.keep (Nat.le_refl _) (Nat.le_refl _)
    simpa only [groupEq,ws] using h
  · intro i j h
    obtain ⟨d,hd,he⟩ := List.mem_iff_getElem.mp ((memFlatPairs i j).2 h)
    let w : Fin q0 := ⟨d,hd⟩
    have eq : onPair w = (i,j) := he
    have ht := hjobs (Fin.castAdd b w)
    simp [jobs,Fin.addCases_left,targetDenial,eq] at ht
    exact u.keep _ ht
  · intro i
    have h : [((hits i).val,false)] ∈ out :=
      inc _ (List.mem_iff_getElem.mpr ⟨i.val,by simp [cs,k,i.isLt],by simp [cs]⟩)
    exact keep _ h (by intro d hd; rw [List.mem_singleton.mp hd]; exact (hits i).isLt)

  · have clen : cs.length = k := by simp [cs]
    rw [clen] at tc
    rw [wlen,allLen] at ec
    simp only [cap,show rectangleCap all = rectangleCap cert.flats from capEq] at ec
    rw [Emission.costAppend]
    change e.cost+(u.cost+0) ≤ exclusionBudget n k (rectangleCap cert.flats) b (q0+b) M
    rw [uc]
    unfold exclusionBudget
    dsimp only
    omega

theorem emitCertificateExclusions (cert : Affine.Certificate n f) (bounded : Bounded n f)
    (M : Nat) (widthBound : ∀ c ∈ f, c.length ≤ M) :
    ∃ b q : Nat, b ≤ cert.flats.length*M ∧ q ≤ cert.flats.length*cert.flats.length+b ∧
    ∃ m, ∃ p : Circuit (n+2) m, ∃ hits : Wiring cert.flats.length m,
      (∀ v, v n = true → v (n+1) = false → ∀ i : Fin cert.flats.length,
        p.evaluate v (hits i).val = Affine.holds cert.flats[i.val] (Affine.valWord n v)) ∧
      ∃ g, ∃ e : Emission f g, Bounded m g ∧ [(n,true)] ∈ g ∧ [(n+1,false)] ∈ g ∧
        (∀ i : Fin cert.flats.length, RowMask g (n+2) m (List.range n) cert.flats[i.val]
          n (n+1) (hits i).val) ∧
        (∀ i j : Fin cert.flats.length, i.val < j.val →
          [((hits i).val,false),((hits j).val,false)] ∈ g) ∧
        (∀ i, [((hits i).val,false)] ∈ g) ∧
        e.cost ≤ exclusionBudget n cert.flats.length (rectangleCap cert.flats) b q M := by
  obtain ⟨b,q,bc,qc,m,p,hits,_,sem,g,e,bg,one,z,mask,pairs,negative,cost⟩ :=
    emitCertificateExclusionsOriented false cert bounded M widthBound
  have real : ∀ i : Fin cert.flats.length, RowMask g (n+2) m (List.range n) cert.flats[i.val]
      n (n+1) (hits i).val := by
    intro i
    simpa [rawCoordinateOrder,show orientRow n false = id from rfl] using mask i
  exact ⟨b,q,bc,qc,m,p,hits,sem,g,e,bg,one,z,real,pairs,negative,cost⟩

private def rawRegression : Cnf := [[(0,true)],[(0,false)]]
private def rawFlats : List Affine.System := [[⟨[true],false⟩],[⟨[true],true⟩]]

private theorem rawCertificate : ∃ cert : Affine.Certificate 1 rawRegression, cert.flats = rawFlats := by
  refine ⟨⟨rawFlats,?_,?_,by decide⟩,rfl⟩
  · simp [rawFlats,List.pairwise_cons]
    intro x h
    cases x with
    | nil => cases h
    | cons a tl =>
      cases tl with
      | nil => cases a <;> decide
      | cons _ _ => simp at h
  · intro a ha
    simp only [rawFlats,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨[(0,true)],by decide,?_⟩
      intro v h hSat
      obtain ⟨l,hl,hs⟩ := hSat
      obtain rfl := List.mem_singleton.mp hl
      change v 0 = true at hs
      simp [Affine.valWord,List.ofFn_succ,Affine.holds,Affine.ok,Affine.deficit,Affine.dot,Affine.bx,hs] at h
    · refine ⟨[(0,false)],by decide,?_⟩
      intro v h hSat
      obtain ⟨l,hl,hs⟩ := hSat
      obtain rfl := List.mem_singleton.mp hl
      change v 0 = false at hs
      simp [Affine.valWord,List.ofFn_succ,Affine.holds,Affine.ok,Affine.deficit,Affine.dot,Affine.bx,hs] at h

/-- The two linked clauses really start in the input, for both signs.
    Both rejection units and their pair exclusion reuse the same hit IDs. -/
example : ∃ m, ∃ hits : Wiring 2 m, ∃ g, ∃ _ : Emission rawRegression g,
    [((hits 0).val,false)] ∈ g ∧ [((hits 1).val,false)] ∈ g ∧
    [((hits 0).val,false),((hits 1).val,false)] ∈ g := by
  obtain ⟨cert,fs⟩ := rawCertificate
  have bounded : Bounded 1 rawRegression := by
    intro c hc l hl
    simp only [rawRegression,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> obtain rfl := List.mem_singleton.mp hl <;> decide
  obtain ⟨_,_,_,_,m,_,hits,_,g,e,_,_,_,_,pairs,units,_⟩ := emitCertificateExclusions cert bounded 1 (by
    intro c hc
    simp only [rawRegression,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> decide)
  have sz : cert.flats.length = 2 := by rw [fs]; rfl
  let w : Wiring 2 m := fun i => hits (Fin.cast sz.symm i)
  exact ⟨m,w,g,e,units _,units _,pairs _ _ (by change 0 < 1; omega)⟩

end HittingXor.ER
