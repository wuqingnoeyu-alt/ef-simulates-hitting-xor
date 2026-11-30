import HittingXor.PrefixWords
import HittingXor.SharedDescent
import HittingXor.StateClauses
import HittingXor.SaturationGates

namespace HittingXor.ER

private theorem resolveHead (pivot : Nat) (a b c : Clause)
    (left : ((pivot,true)::a) ∈ f) (right : ((pivot,false)::b) ∈ f)
    (sub : ∀ l ∈ a++b, l ∈ c) :
    ∃ g, ∃ t : Trace f g, c ∈ g ∧ t.cost ≤ 2 := by
  let tr : Trace f (c :: (a++b) :: f) :=
    .res (s := true) left right (.weak (List.mem_cons_self ..) sub .nil)
  exact ⟨_,tr,List.mem_cons_self ..,Nat.le_refl 2⟩

private theorem coverStep (prev hit cur : Nat) (used : Clause)
    (localRow : [(cur,false),(prev,true),(hit,true)] ∈ f)
    (covered : (prev,false)::used ∈ f) :
    ∃ g, ∃ t : Trace f g, (cur,false)::(hit,true)::used ∈ g ∧ t.cost ≤ 3 := by
  let a : Clause := [(cur,false),(hit,true)]
  let t : Trace f (((prev,true)::a)::f) :=
    .weak localRow (by simp [a,or_assoc,or_comm,or_left_comm]) .nil
  obtain ⟨g,u,hc,hu⟩ := resolveHead prev a used ((cur,false)::(hit,true)::used)
    (List.mem_cons_self ..) (t.keep _ covered) (by simp [a,List.mem_append,or_assoc])
  exact ⟨g,t.thenDo u,hc,by rw [Trace.costThen]; change 1+u.cost ≤ 3; omega⟩

private theorem excludeStep (prev hit cur future : Nat)
    (localRow : [(cur,false),(prev,true),(hit,true)] ∈ f)
    (before : [(prev,false),(future,false)] ∈ f)
    (pair : [(hit,false),(future,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(cur,false),(future,false)] ∈ g ∧ t.cost ≤ 6 := by
  let a : Clause := [(cur,false),(hit,true)]
  let t : Trace f (((prev,true)::a)::f) :=
    .weak localRow (by simp [a,or_assoc,or_comm,or_left_comm]) .nil
  let left : Clause := [(hit,true),(cur,false),(future,false)]
  obtain ⟨g,u,h,hu⟩ := resolveHead prev a [(future,false)] left
    (List.mem_cons_self ..) (t.keep _ before)
    (by simp [a,left,or_assoc,or_comm,or_left_comm])
  obtain ⟨out,v,hv,vc⟩ := resolveHead hit [(cur,false),(future,false)] [(future,false)]
    [(cur,false),(future,false)] h (u.keep _ (t.keep _ pair)) (by simp)
  exact ⟨out,t.thenDo (u.thenDo v),hv,by
    rw [Trace.costThen,Trace.costThen]; change 1+(u.cost+v.cost) ≤ 6; omega⟩

def leafLowTerminal (seed : Nat) (steps : List (Nat × Nat)) : Nat :=
  match steps with
  | [] => seed
  | (_,out)::rest => leafLowTerminal out rest

/-- Local low-bit consequences of the actual accumulator, in addition order.
    The clause preserves original hit indices even if some literals alias. -/
def leafLocalRows (seed : Nat) (steps : List (Nat × Nat)) : Cnf :=
  match steps with
  | [] => []
  | (hit,out)::rest =>
    [(out,false),(seed,true),(hit,true)] :: leafLocalRows out rest

private theorem liftExcluded (lo : Nat) (hits : List Nat) (zero : [(lo,false)] ∈ f) :
    ∃ g, ∃ t : Trace f g, (∀ h ∈ hits, [(lo,false),(h,false)] ∈ g) ∧
      t.cost ≤ hits.length := by
  let cs := hits.map (fun h => [(lo,false),(h,false)])
  obtain ⟨g,t,h,tc⟩ := deriveBatch f cs 1 (by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    let add : Trace f ([(lo,false),(a,false)]::f) := .weak zero (by simp) .nil
    exact ⟨_,add,List.mem_cons_self ..,Nat.le_refl 1⟩)
  exact ⟨g,t,fun a ha => h _ (List.mem_map.mpr ⟨a,ha,rfl⟩),by simpa [cs] using tc⟩

/-- Chronological resolution/weakening on *existing* low-bit IDs. No second
    OR circuit is required. The composable potential is quadratic in hits,
    independently of the size of the affine descriptions of those hits. -/
theorem emitLeafLowCoverFrom (steps : List (Nat × Nat)) (seed : Nat) (used : Clause)
    (cover : (seed,false)::used ∈ f)
    (seedExclude : ∀ p ∈ steps, [(seed,false),(p.1,false)] ∈ f)
    (apart : steps.Pairwise (fun p q => [(p.1,false),(q.1,false)] ∈ f))
    (rows : ∀ c ∈ leafLocalRows seed steps, c ∈ f) :
    ∃ g, ∃ t : Trace f g,
      (leafLowTerminal seed steps,false) ::
        ((steps.reverse.map (fun p => (p.1,true))) ++ used) ∈ g ∧
      t.cost ≤ 6*steps.length*steps.length+3*steps.length := by
  induction steps generalizing seed used f with
  | nil => exact ⟨f,.nil,cover,by simp [Trace.cost]⟩
  | cons x xs ih =>
    obtain ⟨hit,out⟩ := x
    have row : [(out,false),(seed,true),(hit,true)] ∈ f := rows _ (List.mem_cons_self ..)
    obtain ⟨head,add,hc,ac⟩ := coverStep seed hit out used row cover
    obtain ⟨pairs,tailPairs⟩ := List.pairwise_cons.mp apart
    let cs := xs.map (fun p => [(out,false),(p.1,false)])
    obtain ⟨mid,exclude,all,ec⟩ := deriveBatch head cs 6 (by
      intro c hc
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact excludeStep seed hit out q.1 (add.keep _ row)
        (add.keep _ (seedExclude q (List.mem_cons_of_mem _ hq))) (add.keep _ (pairs q hq)))
    let pre := add.thenDo exclude
    obtain ⟨g,t,h,tc⟩ := ih out ((hit,true)::used) (exclude.keep _ hc)
      (fun p hp => all _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      (tailPairs.imp (fun hh => pre.keep _ hh))
      (fun c hc => pre.keep _ (rows c (List.mem_cons_of_mem _ hc)))
    refine ⟨g,pre.thenDo t,?_,?_⟩
    · simpa [leafLowTerminal,List.reverse_cons,List.map_append,List.append_assoc] using h
    · rw [Trace.costThen,Trace.costThen]
      simp only [cs,List.length_map] at ec
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega

theorem emitLeafLowCover (steps : List (Nat × Nat)) (seed : Nat)
    (zero : [(seed,false)] ∈ f)
    (apart : steps.Pairwise (fun p q => [(p.1,false),(q.1,false)] ∈ f))
    (rows : ∀ c ∈ leafLocalRows seed steps, c ∈ f) :
    ∃ g, ∃ t : Trace f g,
      (leafLowTerminal seed steps,false) :: steps.reverse.map (fun p => (p.1,true)) ∈ g ∧
      t.cost ≤ 6*steps.length*steps.length+4*steps.length := by
  obtain ⟨g,t,h,tc⟩ := liftExcluded seed (steps.map Prod.fst) zero
  obtain ⟨out,u,cover,cost⟩ := emitLeafLowCoverFrom steps seed [] (t.keep _ zero)
    (fun p hp => h _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    (apart.imp (fun hh => t.keep _ hh)) (fun c hc => t.keep _ (rows c hc))
  refine ⟨out,t.thenDo u,by simpa using cover,?_⟩
  rw [Trace.costThen]
  simp only [List.length_map] at tc
  omega

private theorem knownColumn (a b c : Fin base) :
    KnownTransfer (wordColumnInputs a b c) (fun _ => true) (fun j => [a.val,b.val,c.val].contains j) := by
  intro i _
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases h with h | h | h <;> simp [wordColumnInputs,h]

private theorem columnKnownBound (a b c : Fin base) (j : Nat) (h : j ∈ [a.val,b.val,c.val]) :
    j < base := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> exact Fin.isLt _

private theorem zeroColumnImplication (a b c : Fin base) (i : Fin 14) (out : i = 12 ∨ i = 13) :
    let w := wordColumnInputs a b c
    let q := posAdder.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [(a.val,true),(b.val,true),(c.val,true),((q.outputWires i).val,false)] ∈ g ∧
      t.cost ≤ 87 := by
  dsimp only
  let w := wordColumnInputs a b c
  let q := posAdder.instantiate w
  have ready : posAdder.available (fun _ => true) i.val = true := by
    rcases out with rfl | rfl <;> decide
  have freshOut : 3 ≤ i.val := by rcases out with rfl | rfl <;> decide
  have bv : posAdder.evaluate (fun _ => false) (i.val) = false := by
    rcases out with rfl | rfl <;> decide
  apply posAdder.emitWiredRow w i freshOut (fun _ => false) (fun _ => false)
    (by intro _; rfl) (fun _ => true) (fun j => [a.val,b.val,c.val].contains j)
    (knownColumn a b c) ready
  · intro j hj
    change (j,true) ∈ _
    have hm : j ∈ [a.val,b.val,c.val] := by simpa using hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,true_and] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  · intro j hj
    exact columnKnownBound a b c j (by simpa using hj)
  · rw [bv]
    simp [w]

private theorem copyClause (c d : Clause) (h : c ∈ f) (hh : ∀ l ∈ c, l ∈ d) :
    ∃ g, ∃ t : Trace f g, d ∈ g ∧ t.cost ≤ 1 := by
  exact ⟨_,.weak (b := d) h hh .nil,List.mem_cons_self ..,Nat.le_refl _⟩

/-- Exact least significant column of the accumulator. Its sum implies
    that one operand was true, and its carry is forced low by the previous
    running-low exclusion. Both statements name the real ripple IDs. -/
theorem emitLeafLowColumn (a b zero : Fin base) (zeroUnit : [(zero.val,false)] ∈ f)
    (exclude : [(a.val,false),(b.val,false)] ∈ f) :
    let w := wordColumnInputs a b zero
    let q := posAdder.instantiate w
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [((q.outputWires 12).val,false),(a.val,true),(b.val,true)] ∈ g ∧
      [((q.outputWires 13).val,false)] ∈ g ∧ t.cost ≤ 851 := by
  dsimp only
  let w := wordColumnInputs a b zero
  let q := posAdder.instantiate w
  let low := (q.outputWires 12).val
  let carry := (q.outputWires 13).val
  obtain ⟨d,tr,h,z⟩ := zeroColumnImplication (f := f) a b zero 12 (.inl rfl)
  let goal : Clause := [(low,false),(a.val,true),(b.val,true)]
  let roll : Clause := [(zero.val,true),(low,false),(a.val,true),(b.val,true)]
  obtain ⟨p,reorder,hr,rc⟩ := copyClause _ roll h (by simp [roll,low,w,q,or_assoc,or_comm,or_left_comm])
  have unit : [(zero.val,false)] ∈ p := reorder.keep _ (tr.keep _ (q.circuit.keep _ _ zeroUnit))
  obtain ⟨s,rest,hs,sc⟩ := stripUnitPrefix [(zero.val,true)] goal hr (by
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact unit)
  let xs := [a.val,b.val,zero.val]
  let known := fun j => xs.contains j
  have size := wordColumnSize w
  have freshCarry : base ≤ carry :=
    posAdder.instantiateFreshOutput w 13 (by decide)
  have availCarry : q.circuit.available known carry = true :=
    posAdder.instantiateAvailable w (knownColumn a b zero) 13 (by decide)
  have denied {v : Valuation} (ids : Nat) (hm : ids ∈ xs) (s : Bool) (ev : v ids = !s) :
      q.circuit.available known ids = true ∧ q.circuit.evaluate v ids = !s := by
    have bound := columnKnownBound a b zero _ hm
    rw [q.circuit.availableBelow _ bound,q.circuit.evaluateBelow _ bound]
    exact ⟨by simpa [known] using hm,ev⟩
  obtain ⟨d2,cu,hcarry,uc⟩ := q.circuit.emitLocalFrom (f := f) (c := [(carry,false)])
    (w := 2) xs (columnKnownBound a b zero) (by
      intro v
      cases ez : v zero.val
      · cases ea : v a.val <;> cases eb : v b.val
        all_goals first
        | apply Or.inl
          have h := congrArg Prod.snd (wordColumnEvaluation a b zero v)
          change q.circuit.evaluate v carry = (addBit (v a.val) (v b.val) (v zero.val)).2 at h
          have h' : q.circuit.evaluate v carry = false := by simpa [ea,eb,ez,addBit] using h
          exact ⟨carry,freshCarry,availCarry,by simp [h']⟩
        | apply Or.inr
          refine ⟨_,exclude,by simp,?_⟩
          intro l hl
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl
          · exact denied _ (by simp [xs]) false ea
          · exact denied _ (by simp [xs]) false eb
      · apply Or.inr
        refine ⟨_,zeroUnit,by simp,?_⟩
        intro l hl
        obtain rfl := List.mem_singleton.mp hl
        exact denied _ (by simp [xs]) false ez)
  let pre := tr.thenDo (reorder.thenDo rest)
  obtain ⟨out,t,keep,tc⟩ := cu.rebase s pre.keep
  refine ⟨out,pre.thenDo t,t.keep _ hs,keep _ hcarry,?_⟩
  have gap : q.finish-base = 11 := by have e : q.finish = base+11 := size; omega
  rw [gap] at uc
  change cu.cost+2 ≤ 760 at uc
  simp only [pre,Trace.costThen,tc]
  change rest.cost ≤ 1 at sc
  omega

/-- Clear both outputs of a real upper ripple column using its two zero
    addend bits and the zero carry from the previous column. -/
theorem emitLeafClearColumn (a b c : Fin base)
    (a0 : [(a.val,false)] ∈ f) (b0 : [(b.val,false)] ∈ f) (c0 : [(c.val,false)] ∈ f) :
    let q := posAdder.instantiate (wordColumnInputs a b c)
    ∃ g, ∃ t : Trace (q.circuit.output f) g,
      [((q.outputWires 12).val,false)] ∈ g ∧
      [((q.outputWires 13).val,false)] ∈ g ∧ t.cost ≤ 180 := by
  dsimp only
  let q := posAdder.instantiate (wordColumnInputs a b c)
  have gen (i : Fin 14) (hi : i = 12 ∨ i = 13) :
      ∃ g, ∃ t : Trace (q.circuit.output f) g,
        [((q.outputWires i).val,false)] ∈ g ∧ t.cost ≤ 90 := by
    obtain ⟨g,t,imp,tc⟩ := zeroColumnImplication (f := f) a b c i hi
    obtain ⟨out,u,hu,uc⟩ := stripUnitPrefix [(a.val,true),(b.val,true),(c.val,true)]
      [((q.outputWires i).val,false)] imp (by
        intro l hl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact t.keep _ (q.circuit.keep _ _ a0)
        · exact t.keep _ (q.circuit.keep _ _ b0)
        · exact t.keep _ (q.circuit.keep _ _ c0))
    exact ⟨out,t.thenDo u,hu,by rw [Trace.costThen]; change u.cost ≤ 3 at uc; omega⟩
  obtain ⟨mid,t,ml,tc⟩ := gen 12 (.inl rfl)
  obtain ⟨next,u,mr,uc⟩ := gen 13 (.inr rfl)
  obtain ⟨out,z,inc,zc⟩ := u.rebase mid t.keep
  exact ⟨out,t.thenDo z,z.keep _ ml,inc _ mr,by rw [Trace.costThen,zc]; omega⟩

/-- All-zero ripple suffix with real carry wires and no cut on the width
    of the word. The upper-column units survive later fresh allocation. -/
theorem emitClearRipple (xs : List (Fin base × Fin base)) (carry : Fin base)
    (c0 : [(carry.val,false)] ∈ f)
    (input : ∀ x ∈ xs, [(x.1.val,false)] ∈ f ∧ [(x.2.val,false)] ∈ f) :
    let p := buildWord xs carry
    ∃ g, ∃ t : Trace (p.circuit.output f) g,
      (∀ w ∈ p.sum, [(w.val,false)] ∈ g) ∧
      [(p.carry.val,false)] ∈ g ∧ t.cost ≤ 180*xs.length := by
  cases xs with
  | nil =>
    rw [buildWord]
    exact ⟨f,.nil,by simp,c0,by simp [Trace.cost]⟩
  | cons x xs =>
    obtain ⟨a,b⟩ := x
    rw [buildWord]
    dsimp only
    let w := wordColumnInputs a b carry
    let q := posAdder.instantiate w
    have le : base ≤ q.finish := by rw [wordColumnSize]; omega
    let ys := xs.map (fun x => (wordUp le x.1,wordUp le x.2))
    let r := buildWord ys (q.outputWires 13)
    have grow : q.finish ≤ r.finish := by rw [r.size]; omega
    have h0 := input (a,b) (List.mem_cons_self ..)
    obtain ⟨g,t,hLow,hCarry,tc⟩ := emitLeafClearColumn a b carry h0.1 h0.2 c0
    have ins (p : Fin q.finish × Fin q.finish) (h : p ∈ ys) :
        [(p.1.val,false)] ∈ g ∧ [(p.2.val,false)] ∈ g := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,r⟩ := input p (List.mem_cons_of_mem _ hp)
      exact ⟨t.keep _ (q.circuit.keep _ _ l),t.keep _ (q.circuit.keep _ _ r)⟩
    obtain ⟨h,u,high,last,uc⟩ := emitClearRipple ys (q.outputWires 13) hCarry ins
    let all := q.circuit.thenDo r.circuit
    let target := r.circuit.output (q.circuit.output f)
    have eq : all.output f = target := q.circuit.outputThen r.circuit f
    obtain ⟨mid,v,keep,vc⟩ := t.rebase target (r.circuit.keep _)
    obtain ⟨out,z,done,zc⟩ := u.rebase mid (r.circuit.outputSub _ _ _ v.keep keep)
    change ∃ g, ∃ t : Trace (all.output f) g,
      (∀ w ∈ wordUp grow (q.outputWires 12)::r.sum, [(w.val,false)] ∈ g) ∧
      [(r.carry.val,false)] ∈ g ∧ t.cost ≤ 180*((a,b)::xs).length
    refine ⟨out,eq.symm ▸ v.thenDo z,?_,done _ last,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hd
      · exact z.keep _ (keep _ hLow)
      · exact done _ (high _ hd)
    · have ec {A B C : Cnf} (e : A = B) (t : Trace B C) :
          (e.symm ▸ t : Trace A C).cost = t.cost := by cases e; rfl
      rw [ec eq,Trace.costThen,vc,zc]
      simp only [ys,List.length_map] at uc
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
termination_by xs.length
decreasing_by
  simp_wf
  simp_all [ys]

/-- One entire addition in the original leaf count. The returned low ID
    is exactly the head of the computed word; every higher physical bit
    and the outgoing carry receive zero units. -/
theorem emitLeafRipple (a b zero : Fin base) (xs : List (Fin base × Fin base))
    (zeroUnit : [(zero.val,false)] ∈ f) (apart : [(a.val,false),(b.val,false)] ∈ f)
    (input : ∀ x ∈ xs, [(x.1.val,false)] ∈ f ∧ [(x.2.val,false)] ∈ f) :
    let p := buildWord ((a,b)::xs) zero
    ∃ low : Fin p.finish, ∃ high : List (Fin p.finish), ∃ g, ∃ t : Trace (p.circuit.output f) g,
      p.sum = low::high ∧ [(low.val,false),(a.val,true),(b.val,true)] ∈ g ∧
      (∀ w ∈ high, [(w.val,false)] ∈ g) ∧ [(p.carry.val,false)] ∈ g ∧
      t.cost ≤ 851+180*xs.length := by
  rw [buildWord]
  dsimp only
  let w := wordColumnInputs a b zero
  let q := posAdder.instantiate w
  have le : base ≤ q.finish := by rw [wordColumnSize]; omega
  let ys := xs.map (fun x => (wordUp le x.1,wordUp le x.2))
  let r := buildWord ys (q.outputWires 13)
  have grow : q.finish ≤ r.finish := by rw [r.size]; omega
  obtain ⟨g,t,hLow,hCarry,tc⟩ := emitLeafLowColumn a b zero zeroUnit apart
  have ins (p : Fin q.finish × Fin q.finish) (h : p ∈ ys) :
      [(p.1.val,false)] ∈ g ∧ [(p.2.val,false)] ∈ g := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,r⟩ := input p hp
    exact ⟨t.keep _ (q.circuit.keep _ _ l),t.keep _ (q.circuit.keep _ _ r)⟩
  obtain ⟨h,u,high,last,uc⟩ := emitClearRipple ys (q.outputWires 13) hCarry ins
  let all := q.circuit.thenDo r.circuit
  let target := r.circuit.output (q.circuit.output f)
  have eq : all.output f = target := q.circuit.outputThen r.circuit f
  obtain ⟨mid,v,keep,vc⟩ := t.rebase target (r.circuit.keep _)
  obtain ⟨out,z,done,zc⟩ := u.rebase mid (r.circuit.outputSub _ _ _ v.keep keep)
  refine ⟨wordUp grow (q.outputWires 12),r.sum,out,eq.symm ▸ v.thenDo z,rfl,
    z.keep _ (keep _ hLow),fun i hi => done _ (high i hi),done _ last,?_⟩
  have ec {A B C : Cnf} (e : A = B) (t : Trace B C) :
      (e.symm ▸ t : Trace A C).cost = t.cost := by cases e; rfl
  rw [ec eq,Trace.costThen,vc,zc]
  simp only [ys,List.length_map] at uc
  omega

/-- A saturated leaf resolves its already proved low-bit implication
    to the positive covering clause, reusing the actual canonical hit IDs. -/
theorem closeSaturatedLeaf (seed : Nat) (hits : Clause)
    (cover : (seed,false)::hits ∈ f) (one : [(seed,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, hits ∈ g ∧ t.cost = 1 := by
  let t : Trace f (hits::f) := .res (s := true) one cover .nil
  exact ⟨_,t,List.mem_cons_self ..,rfl⟩

/-- A leaf addition advances the cover and future exclusions together
    with the actual higher-bit units. The same low sum wire is used for
    the next addition and for the new covering implication. -/
theorem emitLeafStep (a b zero : Fin base) (xs : List (Fin base × Fin base))
    (used : Clause) (future : List (Fin base))
    (zeroUnit : [(zero.val,false)] ∈ f) (apart : [(a.val,false),(b.val,false)] ∈ f)
    (cover : (a.val,false)::used ∈ f)
    (before : ∀ j ∈ future, [(a.val,false),(j.val,false)] ∈ f)
    (pairs : ∀ j ∈ future, [(b.val,false),(j.val,false)] ∈ f)
    (input : ∀ x ∈ xs, [(x.1.val,false)] ∈ f ∧ [(x.2.val,false)] ∈ f) :
    let p := buildWord ((a,b)::xs) zero
    ∃ low : Fin p.finish, ∃ high : List (Fin p.finish), ∃ g, ∃ t : Trace (p.circuit.output f) g,
      p.sum = low::high ∧
      (low.val,false)::(b.val,true)::used ∈ g ∧
      (∀ j ∈ future, [(low.val,false),(j.val,false)] ∈ g) ∧
      (∀ w ∈ high, [(w.val,false)] ∈ g) ∧ [(p.carry.val,false)] ∈ g ∧
      t.cost ≤ 854+180*xs.length+6*future.length := by
  dsimp only
  let p := buildWord ((a,b)::xs) zero
  obtain ⟨low,high,g,t,eq,row,hz,cz,tc⟩ := emitLeafRipple a b zero xs zeroUnit apart input
  have keep0 (c : Clause) (h : c ∈ f) : c ∈ g := t.keep _ (p.circuit.keep _ _ h)
  obtain ⟨mid,u,newCover,uc⟩ := coverStep a.val b.val low.val used row (keep0 _ cover)
  let next := future.map (fun j => [(low.val,false),(j.val,false)])
  obtain ⟨out,z,newExcl,zc⟩ := deriveBatch mid next 6 (by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact excludeStep a.val b.val low.val j.val (u.keep _ row)
      (u.keep _ (keep0 _ (before j hj))) (u.keep _ (keep0 _ (pairs j hj))))
  refine ⟨low,high,out,t.thenDo (u.thenDo z),eq,z.keep _ newCover,
    (fun j hj => newExcl _ (List.mem_map.mpr ⟨j,hj,rfl⟩)),
    (fun w hw => z.keep _ (u.keep _ (hz w hw))), z.keep _ (u.keep _ cz),?_⟩
  rw [Trace.costThen,Trace.costThen]
  simp only [next,List.length_map] at zc
  omega

end HittingXor.ER
