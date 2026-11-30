import HittingXor.CompactEmission

namespace HittingXor.ER

-- Append-only clauses are stored newest first, as in the proof kernel.
-- These references recover the exact premise used by the current step.
def clauseRef (f : Cnf) (c : Clause) : Nat := f.findIdx (fun x => x == c)

theorem clauseRefBound (c : Clause) (found : c ∈ f) : clauseRef f c < f.length :=
  List.findIdx_lt_length_of_exists ⟨c,found,by simp⟩

theorem clauseRefRead (c : Clause) (found : c ∈ f) : f[clauseRef f c]? = some c := by
  have le := clauseRefBound c found
  have he : f[clauseRef f c]'le == c := List.findIdx_getElem (p := fun x : Clause => x == c) (w := le)
  simpa [List.getElem?_eq_getElem le] using congrArg some (beq_iff_eq.mp he)

def unary (i : Nat) : List Bool := List.replicate i true ++ [false]
def litBits (l : Lit) : List Bool := l.2 :: unary l.1

def clauseBits (c : Clause) : List Bool :=
  (c.flatMap (fun l => true :: litBits l)) ++ [false]

private theorem unaryLength (i : Nat) : (unary i).length = i+1 := by simp [unary]
private theorem litBitsLength (l : Lit) : (litBits l).length = l.1+2 := by
  simp [litBits,unaryLength,Nat.add_assoc]

theorem clauseBitsBound (c : Clause) (n : Nat) (fit : ∀ l ∈ c, l.1 < n) :
    (clauseBits c).length ≤ c.length*(n+2)+1 := by
  have h : (c.flatMap (fun l => true :: litBits l)).length ≤ c.length*(n+2) := by
    induction c with
    | nil => simp
    | cons l rest ih =>
      have one := fit l (List.mem_cons_self ..)
      have tail := ih (fun x hx => fit x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,litBitsLength,
        Nat.add_mul,Nat.one_mul]
      omega
  simpa only [clauseBits,List.length_append,List.length_singleton] using Nat.add_le_add_right h 1

/-- Two-bit opcodes, self-delimiting reference and variable fields,
    and an explicit terminator for a weakening's variable-length clause. -/
def CompactTrace.bits : CompactTrace n f g → List Bool
  | .nil => []
  | @CompactTrace.weak _ F _ a b _ _ t =>
      [false,false] ++ unary (clauseRef F a) ++ clauseBits (compact n b) ++ t.bits
  | @CompactTrace.res _ F _ v a b s _ _ _ _ _ _ t =>
      [false,true] ++ unary (clauseRef F a) ++ unary (clauseRef F b) ++ litBits (v,s) ++ t.bits

def CompactEmission.bits : CompactEmission n f g → List Bool
  | .nil => []
  | @CompactEmission.gate _ _ _ v a b _ _ _ _ t =>
      [true,false] ++ unary v ++ litBits a ++ litBits b ++ t.bits
  | @CompactEmission.truth _ _ _ v _ _ t =>
      [true,true] ++ unary v ++ t.bits
  | .batch t p => t.bits ++ p.bits

def recordLimit (n refs : Nat) : Nat := 2*refs+5+(2*n+3)*(n+2)

theorem CompactTrace.bitsBound (p : CompactTrace n f g) (refs : Nat) (enough : g.length ≤ refs) :
    p.bits.length ≤ p.lines*recordLimit n refs := by
  induction p with
  | nil => simp [bits,lines]
  | @weak F G a b ha _ rest ih =>
    have raf := clauseRefBound a ha
    have live := rest.lengthEq
    have bound : F.length ≤ refs := by simp only [List.length_cons] at live; omega
    have nb := clauseBitsBound (compact n b) n (fun l hl => (compact_mem.mp hl).1)
    have w := compact_length n b
    have scale := Nat.mul_le_mul_right (n+2) w
    have target : (clauseBits (compact n b)).length ≤ (2*n)*(n+2)+1 := by omega
    have price : 2+(clauseRef F a+1)+(clauseBits (compact n b)).length ≤ recordLimit n refs := by
      simp only [recordLimit,Nat.add_mul]
      omega
    simp only [bits,lines,List.length_append,List.length_cons,List.length_nil,unaryLength,Nat.add_mul,Nat.one_mul]
    omega
  | @res F G v a b s ha hb va _ ba _ rest ih =>
    have ra := clauseRefBound a ha
    have rb := clauseRefBound b hb
    have small := ba (v,s) va
    have live := rest.lengthEq
    have bound : F.length ≤ refs := by simp only [List.length_cons] at live; omega
    have price : 2+(clauseRef F a+1)+(clauseRef F b+1)+(v+2) ≤ recordLimit n refs := by
      simp only [recordLimit,Nat.add_mul]
      omega
    simp only [bits,lines,List.length_append,List.length_cons,List.length_nil,unaryLength,
      litBitsLength,Nat.add_mul,Nat.one_mul]
    omega

theorem CompactEmission.bitsBound (p : CompactEmission n f g) (refs : Nat) (enough : g.length ≤ refs) :
    p.bits.length ≤ p.lines*recordLimit n refs := by
  induction p with
  | nil => simp [bits,lines]
  | @gate F G v a b _ _ _ br rest ih =>
    have range : v < n ∧ a.1 < n ∧ b.1 < n := by
      have ha := br [(v,true),flip a,flip b] (by simp [ext])
      exact ⟨ha (v,true) (by simp),ha (flip a) (by simp),ha (flip b) (by simp)⟩
    obtain ⟨vx,ax,bx⟩ := range
    have price : 2+(v+1)+(a.1+2)+(b.1+2) ≤ recordLimit n refs := by
      simp only [recordLimit,Nat.add_mul]
      omega
    have cp : recordLimit n refs ≤ 3*recordLimit n refs := by omega
    simp only [bits,lines,List.length_append,List.length_cons,List.length_nil,unaryLength,
      litBitsLength,Nat.add_mul,Nat.one_mul]
    omega
  | @truth F G v _ small rest ih =>
    have price : 2+(v+1) ≤ recordLimit n refs := by
      simp only [recordLimit,Nat.add_mul]
      omega
    simp only [bits,lines,List.length_append,List.length_cons,List.length_nil,unaryLength,
      Nat.add_mul,Nat.one_mul]
    omega
  | batch t rest ih =>
    have m := rest.lengthEq
    have bound := t.bitsBound refs (by omega)
    simp only [bits,lines,List.length_append,Nat.add_mul]
    omega

/-- Concrete compact proof encoding in terms of the original proof's
    checked operation count and the common gate arena, not an assumed
    constant cost per clause or reference. -/
theorem Emission.compactBits (e : Emission f g) (empty : [] ∈ g)
    (n : Nat) (arena : Bounded n g) :
    ∃ G, ∃ p : CompactEmission n (f.map (compact n)) G,
      [] ∈ G ∧ p.bits.length ≤ (3*e.cost)*recordLimit n (f.length+3*e.cost) := by
  obtain ⟨G,p,done,lines,length,_,_⟩ := e.compactRefutation empty n arena
  exact ⟨G,p,done,
    Nat.le_trans (p.bitsBound _ length) (Nat.mul_le_mul_right _ lines)⟩

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (readUnary xs).map fun (i,rest) => (i+1,rest)

theorem readUnaryAppend (i : Nat) (rest : List Bool) :
    readUnary (unary i ++ rest) = some (i,rest) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show unary (i+1) = true::unary i by simp [unary,List.replicate_succ]]
    change (readUnary (unary i ++ rest)).map _ = _
    rw [ih]
    rfl

def readLit : List Bool → Option (Lit × List Bool)
  | [] => none
  | b::xs => (readUnary xs).map fun (i,rest) => ((i,b),rest)

theorem readLitAppend (l : Lit) (rest : List Bool) :
    readLit (litBits l ++ rest) = some (l,rest) := by
  rcases l with ⟨v,b⟩
  simp [readLit,litBits,readUnaryAppend]

def readClause : Nat → List Bool → Option (Clause × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false::xs => some ([],xs)
  | k+1, true::xs => do
    let (l,tail) ← readLit xs
    let (c,rest) ← readClause k tail
    some (l::c,rest)

theorem readClauseAppend (c : Clause) (rest : List Bool) (fuel : Nat) (enough : c.length < fuel) :
    readClause fuel (clauseBits c ++ rest) = some (c,rest) := by
  induction c generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at enough
    | succ k => rfl
  | cons l c ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      have h : c.length < k := by simpa using enough
      have shape : clauseBits (l::c) = true :: (litBits l ++ clauseBits c) := by
        simp [clauseBits,List.flatMap_cons,List.append_assoc]
      rw [shape]
      simp only [List.cons_append,List.append_assoc,readClause,readLitAppend]
      change (readClause k (clauseBits c++rest)).bind (fun out => some (l::out.1,out.2)) = _
      rw [ih k h]
      rfl

/-- Explicit test: overlapping signs are not required for the source
    duplicate pivot, but replay must still retain its normalized target
    before a fresh truth and gate are added. The final step derives empty. -/
theorem interleavedCompactRegression :
    let f : Cnf := [[(0,true)],[(0,false)]]
    ∃ G, ∃ p : CompactEmission 3 (f.map (compact 3)) G,
      [] ∈ G ∧ p.lines ≤ 15 ∧ p.bits.length ≤ 15*recordLimit 3 17 := by
  let f : Cnf := [[(0,true)],[(0,false)]]
  let dup : Clause := [(0,true),(0,true)]
  let mid : Cnf := [(0,true)]::dup::f
  let seeded : Cnf := [(1,true)]::mid
  let gated : Cnf := ext 2 (0,true) (1,true) ++ seeded
  let first : Trace f mid := .weak (a := [(0,true)]) (b := dup) (by simp [f]) (by simp [dup]) <|
    .res (s := true) (v := 0) (a := [(0,true)]) (b := [])
      (by simp [dup]) (by simp [f]) .nil
  have h1 : fresh 1 mid := by
    intro x hx l hl eq
    have h : l.1 = 0 := by
      simp only [mid,dup,f,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp_all
    omega
  have h2 : fresh 2 seeded := by
    intro x hx l hl eq
    have h : l.1 ≤ 1 := by
      simp only [seeded,mid,dup,f,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
    omega
  let close : Trace gated ([]::gated) := .res (s := true) (v := 0) (a := []) (b := [])
    (by simp [gated,ext,seeded,mid,f]) (by simp [gated,ext,seeded,mid,f]) .nil
  let e : Emission f ([]::gated) := .batch first <| .truth h1 <|
    .gate h2 (by decide) (by decide) (.batch close .nil)
  have fit : Bounded 3 ([]::gated) := by
    intro c hc l hl
    simp only [gated,ext,flip,seeded,mid,dup,f,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    all_goals first | (rcases hl with rfl | rfl | rfl <;> decide) | (rcases hl with rfl | rfl <;> decide)
  obtain ⟨G,p,empty,line,cl,_,_⟩ := e.compactRefutation (List.mem_cons_self ..) 3 fit
  have exactCost : e.cost = 5 := rfl
  refine ⟨G,p,empty,by omega,?_⟩
  have count : G.length ≤ 17 := by change G.length ≤ 2+3*e.cost at cl; omega
  exact Nat.le_trans (p.bitsBound 17 count) (Nat.mul_le_mul_right _ (by omega))

end HittingXor.ER
