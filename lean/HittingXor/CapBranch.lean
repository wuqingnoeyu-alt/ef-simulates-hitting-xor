import HittingXor.AdaptiveCap
import HittingXor.CapTransport
import HittingXor.RegroupTransport

namespace HittingXor.ER

/-- A branch selector is a fresh copy, not a freely chosen variable. Its
    ID can lie outside the two physical comparator intervals. -/
theorem emitSelectorCopy (h : Bounded base f) (flag : Fin base) :
    ∃ g, ∃ e : Emission f g, Bounded (base+1) g ∧
      [(base,false),(flag.val,true)] ∈ g ∧ [(base,true),(flag.val,false)] ∈ g ∧
      e.cost ≤ 2 := by
  let mid := ext base (flag.val,true) (flag.val,true) ++ f
  let target : Clause := [(base,true),(flag.val,false)]
  have a : [(base,false),(flag.val,true)] ∈ mid := by simp [mid,ext]
  have b : [(base,true),(flag.val,false),(flag.val,false)] ∈ mid := by simp [mid,ext,flip]
  let t : Trace mid (target::mid) := .weak b (by simp [target]) .nil
  let e : Emission f (target::mid) :=
    .gate h.fresh (Nat.ne_of_lt flag.isLt) (Nat.ne_of_lt flag.isLt) (.batch t .nil)
  have bound : Bounded (base+1) mid := h.andGate flag.isLt flag.isLt
  refine ⟨_,e,?_,t.keep _ a,List.mem_cons_self ..,Nat.le_refl _⟩
  intro cl hc l hl
  rcases List.mem_cons.mp hc with rfl|hm
  · simp only [target,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans flag.isLt (Nat.lt_succ_self _)
  · exact bound _ hm _ hl

/-- The previous nonoverflow clause follows via the selected next branch.
    The selection has only the two definitional implications of a copy. -/
theorem emitCopiedAdaptiveCapEdge (w : Fin 8 → Nat) (sel parent next : Nat)
    (links : [(w 1,true),(w 2,false),(w 3,false),(w 4,true)] ∈ f)
    (noWrap : [(w 1,false)] ∈ f)
    (parentSame : [(w 4,false),(parent,true)] ∈ f)
    (active : [(sel,false),(w 2,true)] ∈ f) (inactive : [(sel,true),(w 2,false)] ∈ f)
    (onLeft : [(sel,true),(next,false),(w 2,true)] ∈ f)
    (onRight : [(sel,false),(next,false),(w 3,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(next,false),(parent,true)] ∈ g ∧ t.cost ≤ 21 := by
  obtain ⟨g,t,core,ct⟩ := stripUnitPrefix [(w 1,true)]
    [(w 2,false),(w 3,false),(w 4,true)] links
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact noWrap)
  change t.cost ≤ 1 at ct
  obtain ⟨h,u,p,cu⟩ := orientedResolve (w 4) _ _
    [(w 2,false),(w 3,false)] [(parent,true)] [(w 2,false),(w 3,false),(parent,true)]
    core (t.keep _ parentSame) (by simp [or_comm,or_left_comm]) (by simp) (by simp)
  let first := t.thenDo u
  obtain ⟨i,v,j,cv⟩ := orientedResolve (w 3) _ _
    [(sel,false),(next,false)] [(w 2,false),(parent,true)]
    [(sel,false),(next,false),(w 2,false),(parent,true)] (first.keep _ onRight) p
    (by simp [or_comm,or_left_comm]) (by simp [or_comm,or_left_comm]) (by simp)
  let second := first.thenDo v
  obtain ⟨k,r,right,cr⟩ := orientedResolve (w 2) _ _
    [(sel,false)] [(sel,false),(next,false),(parent,true)]
    [(sel,false),(next,false),(parent,true)] (second.keep _ active) j
    (by simp [or_comm]) (by simp [or_comm,or_left_comm]) (by simp)
  let third := second.thenDo r
  obtain ⟨l,s,left,cs⟩ := orientedResolve (w 2) _ _
    [(sel,true),(next,false)] [(sel,true)] [(sel,true),(next,false),(parent,true)]
    (third.keep _ onLeft) (third.keep _ inactive)
    (by simp [or_comm,or_left_comm]) (by simp [or_comm]) (by simp)
  let fourth := third.thenDo s
  obtain ⟨g,z,done,cz⟩ := orientedResolve sel _ _
    [(next,false),(parent,true)] [(next,false),(parent,true)] [(next,false),(parent,true)]
    left (s.keep _ right) (by simp) (by simp) (by simp)
  refine ⟨g,fourth.thenDo z,done,?_⟩
  simp only [fourth,third,second,first,Trace.costThen]
  omega


private theorem CapRipple.endIsSeed (p : CapRipple f lo hi seed [] out) : out = seed := by
  cases p
  rfl

/-- A nonempty physical comparator always ends in an output in its
    own fresh interval, even when all input bits share a source wire. -/
theorem CapRipple.outputRange (cmp : CapRipple f lo hi seed xs last) (nonempty : xs ≠ []) :
    lo ≤ last ∧ last < hi := by
  induction cmp with
  | nil => exact False.elim (nonempty rfl)
  | @cons rest out ids s defs range tail ih =>
    cases rest with
    | nil =>
      rw [tail.endIsSeed]
      exact range 9 (by decide) (by decide)
    | cons _ _ => exact ih (by simp)

private theorem alignIdenticalPins (xs : List Nat) :
    AlignedWires (GuardedLitEq f c)
      (xs.map fun i => (i,true)) (xs.map fun i => (i,true)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (Or.inl rfl) ih

set_option maxRecDepth 8192 in
/-- Guarded equality of real adjacent child/parent counts gives a
    clausal backwards implication on their actual comparator flags. -/
theorem emitSelectedCapFlag (a b cap : List Nat) (sel : Nat) (bit : Bool)
    (earlier : CapRipple f loA hiA seedA
      ((a.map fun i => (i,true)).zip (cap.map fun i => (i,true))) flagA)
    (later : CapRipple f loB hiB seedB
      ((b.map fun i => (i,true)).zip (cap.map fun i => (i,true))) flagB)
    (apart : hiA ≤ loB ∨ hiB ≤ loA)
    (external : (sel < loA ∨ hiA ≤ sel) ∧ (sel < loB ∨ hiB ≤ sel))
    (counts : AlignedWires (GuardedWireEq f [(sel,!bit)]) a b)
    (seeds : GuardedWireEq f [(sel,!bit)] seedA seedB)
    (hasColumn : a ≠ [] ∧ b ≠ [] ∧ cap ≠ []) :
    ∃ g, ∃ t : Trace f g, [(sel,!bit),(flagB,false),(flagA,true)] ∈ g ∧
      t.cost ≤ 2+3367*a.length := by
  have hA : (a.map fun i => (i,true)).zip (cap.map fun i => (i,true)) ≠ [] := by
    cases a <;> cases cap <;> simp_all
  have hB : (b.map fun i => (i,true)).zip (cap.map fun i => (i,true)) ≠ [] := by
    cases b <;> cases cap <;> simp_all
  obtain ⟨l1,l2⟩ := earlier.outputRange hA
  obtain ⟨r1,r2⟩ := later.outputRange hB
  have neq : flagB ≠ flagA := by rcases apart with e|e <;> omega
  have incl := counts.map (fun i => (i,true)) (fun i => (i,true)) (fun _ _ h => GuardedLitEq.fromWire h)
  obtain ⟨mid,t,flags,tc⟩ := earlier.congruence later apart [(sel,!bit)] (fun _ => bit)
    (by intro q h; rw [List.mem_singleton.mp h]; simp)
    (by intro q h; rw [List.mem_singleton.mp h]; exact external) seeds (incl.zip (alignIdenticalPins cap))
  obtain ⟨g,r,eq,rc⟩ := guardedEqSymm [(sel,!bit)] flagA flagB flags
  rcases eq with e|e
  · exact False.elim (neq e)
  · refine ⟨g,t.thenDo r,e true,?_⟩
    rw [Trace.costThen]
    simp only [List.length_zip,List.length_map] at tc
    change t.cost ≤ 3367*min a.length cap.length at tc
    have bound := Nat.mul_le_mul_left 3367 (Nat.min_le_left a.length cap.length)
    omega

end HittingXor.ER
