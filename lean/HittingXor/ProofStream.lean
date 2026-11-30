import HittingXor.CompactEncoding

namespace HittingXor.ER

/-- Concrete records in the checked stream. References are the current
    append-only arena indices. These constructors do not perform inference. -/
inductive ProofRecord where
  | weak (premise : Nat) (target : Clause)
  | resolve (left right : Nat) (pivot : Lit)
  | gate (name : Nat) (left right : Lit)
  | truth (name : Nat)
  deriving DecidableEq

def ProofRecord.bits : ProofRecord → List Bool
  | .weak a b => [false,false] ++ unary a ++ clauseBits b
  | .resolve a b p => [false,true] ++ unary a ++ unary b ++ litBits p
  | .gate v a b => [true,false] ++ unary v ++ litBits a ++ litBits b
  | .truth v => [true,true] ++ unary v

def ProofRecord.fits (clauseFuel : Nat) : ProofRecord → Prop
  | .weak _ t => t.length < clauseFuel
  | _ => True

def readProofRecord (clauseFuel : Nat) : List Bool → Option (ProofRecord × List Bool)
  | false::false::rest => do
    let (a,more) ← readUnary rest
    let (b,last) ← readClause clauseFuel more
    pure (.weak a b,last)
  | false::true::rest => do
    let (a,more) ← readUnary rest
    let (b,p) ← readUnary more
    let (l,last) ← readLit p
    pure (.resolve a b l,last)
  | true::false::rest => do
    let (v,more) ← readUnary rest
    let (a,p) ← readLit more
    let (b,last) ← readLit p
    pure (.gate v a b,last)
  | true::true::rest => do
    let (v,last) ← readUnary rest
    pure (.truth v,last)
  | _ => none

theorem readProofRecordRoundTrip (r : ProofRecord) (clauseFuel : Nat)
    (fit : r.fits clauseFuel) (tail : List Bool) :
    readProofRecord clauseFuel (r.bits ++ tail) = some (r,tail) := by
  cases r with
  | weak a b =>
    simp [ProofRecord.bits,List.append_assoc,readProofRecord,readUnaryAppend,
      readClauseAppend b _ _ fit]
  | resolve a b p => simp [ProofRecord.bits,List.append_assoc,readProofRecord,readUnaryAppend,readLitAppend]
  | gate v a b => simp [ProofRecord.bits,List.append_assoc,readProofRecord,readUnaryAppend,readLitAppend]
  | truth v => simp [ProofRecord.bits,List.append_assoc,readProofRecord,readUnaryAppend]

def CompactTrace.records : CompactTrace n f g → List ProofRecord
  | .nil => []
  | @CompactTrace.weak _ F _ a b _ _ t => .weak (clauseRef F a) (compact n b) :: t.records
  | @CompactTrace.res _ F _ v a b s _ _ _ _ _ _ t =>
    .resolve (clauseRef F a) (clauseRef F b) (v,s) :: t.records

def CompactEmission.records : CompactEmission n f g → List ProofRecord
  | .nil => []
  | @CompactEmission.gate _ _ _ v a b _ _ _ _ t => .gate v a b :: t.records
  | @CompactEmission.truth _ _ _ v _ _ t => .truth v :: t.records
  | .batch t p => t.records ++ p.records

theorem CompactTrace.bitsEqRecords (t : CompactTrace n f g) :
    t.bits = t.records.flatMap ProofRecord.bits := by
  induction t <;> simp_all [CompactTrace.bits,CompactTrace.records,ProofRecord.bits]

theorem CompactEmission.bitsEqRecords (p : CompactEmission n f g) :
    p.bits = p.records.flatMap ProofRecord.bits := by
  induction p <;> simp_all [CompactEmission.bits,CompactEmission.records,ProofRecord.bits,
    CompactTrace.bitsEqRecords]

theorem CompactTrace.recordsFit (t : CompactTrace n f g) :
    ∀ r ∈ t.records, r.fits (2*n+1) := by
  induction t with
  | nil => simp [records]
  | weak ha sub t ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.lt_succ_of_le (compact_length _ _)
    · exact ih _ rest
  | res ha hb a b ab bb t ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | rest
    · trivial
    · exact ih _ rest

theorem CompactEmission.recordsFit (p : CompactEmission n f g) :
    ∀ r ∈ p.records, r.fits (2*n+1) := by
  induction p with
  | nil => simp [records]
  | gate fr ha hb range p ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | rest
    · trivial
    · exact ih _ rest
  | truth fr range p ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | rest
    · trivial
    · exact ih _ rest
  | batch t p ih =>
    intro r h
    exact (List.mem_append.mp h).elim (t.recordsFit r) (ih r)

/-- Parse until end-of-stream. Fuel must at least equal encoded bit length
    plus one; a two-bit opcode ensures every emitted record makes progress. -/
def readProofRecords (clauseFuel : Nat) : Nat → List Bool → Option (List ProofRecord)
  | 0, _ => none
  | _+1, [] => some []
  | fuel+1, b::bs => do
    let (rec,tail) ← readProofRecord clauseFuel (b::bs)
    let rest ← readProofRecords clauseFuel fuel tail
    pure (rec::rest)

private theorem recordsFuel (rs : List ProofRecord) :
    rs.length ≤ (rs.flatMap ProofRecord.bits).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h : 1 ≤ r.bits.length := by cases r <;> simp [ProofRecord.bits]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

private theorem decodeRecords {fuel clauseFuel : Nat} (rs : List ProofRecord)
    (count : rs.length < fuel) (fit : ∀ r ∈ rs, r.fits clauseFuel) :
    readProofRecords clauseFuel fuel (rs.flatMap ProofRecord.bits) = some rs := by
  induction rs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at count
    | succ fuel => rfl
  | cons r rs ih =>
    cases fuel with
    | zero => simp at count
    | succ fuel =>
      have tail := ih (fuel := fuel) (by simp at count; omega)
        (fun x hx => fit x (List.mem_cons_of_mem _ hx))
      have record := readProofRecordRoundTrip r clauseFuel (fit r (List.mem_cons_self ..))
        (rs.flatMap ProofRecord.bits)
      cases r <;> simp [ProofRecord.bits,List.append_assoc] at record <;>
        simp [List.flatMap_cons,ProofRecord.bits,readProofRecords,record,tail]

theorem CompactEmission.recordsRoundTrip (p : CompactEmission n f g) :
    readProofRecords (2*n+1) (p.bits.length+1) p.bits = some p.records := by
  rw [p.bitsEqRecords]
  exact decodeRecords _ (Nat.lt_succ_of_le (recordsFuel p.records)) p.recordsFit


private def checkFresh (f : Cnf) (v : Nat) : Bool :=
  f.all (fun c => c.all (fun l => l.1 != v))

private theorem checkFreshTrue {f : Cnf} {v : Nat} (h : fresh v f) : checkFresh f v = true := by
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro l hl
  simpa using h c hc l hl

/-- Replay one parsed record against its referenced premises. -/
def applyProofRecord (n : Nat) (f : Cnf) : ProofRecord → Option Cnf
  | .weak i target => do
    let a ← f[i]?
    if a.all (fun l => target.contains l) then some (target::f) else none
  | .resolve i j (v,b) => do
    let a ← f[i]?
    let c ← f[j]?
    if a.contains (v,b) && c.contains (v,!b) then
      some (compact n (removePivot (v,b) a ++ removePivot (v,!b) c) :: f)
    else none
  | .gate v a b =>
    if v < n ∧ a.1 < n ∧ b.1 < n ∧ a.1 ≠ v ∧ b.1 ≠ v ∧ checkFresh f v then
      some ((ext v a b).map (compact n) ++ f)
    else none
  | .truth v =>
    if v < n ∧ checkFresh f v then some (compact n [(v,true)] :: f) else none

def replayProofRecords (n : Nat) (f : Cnf) : List ProofRecord → Option Cnf
  | [] => some f
  | r::rs => (applyProofRecord n f r).bind (fun g => replayProofRecords n g rs)

private theorem replayAppend (n : Nat) (f : Cnf) (xs ys : List ProofRecord) :
    replayProofRecords n f (xs++ys) =
      (replayProofRecords n f xs).bind (fun g => replayProofRecords n g ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    cases h : applyProofRecord n f r <;> simp [replayProofRecords,h,ih]

theorem CompactTrace.replayRecords (t : CompactTrace n f g) :
    replayProofRecords n f t.records = some g := by
  induction t with
  | nil => rfl
  | @weak F G a b ha sub tail ih =>
    have check : a.all (fun l => (compact n b).contains l) = true := by
      apply List.all_eq_true.mpr
      intro l hl
      exact List.contains_iff_mem.mpr (sub l hl)
    have ok : applyProofRecord n F (.weak (clauseRef F a) (compact n b)) =
        some (compact n b :: F) := by
      simp only [applyProofRecord,clauseRefRead a ha]
      change (if a.all (fun l => (compact n b).contains l) then
        some (compact n b :: F) else none) = _
      rw [if_pos check]
    simp [records,replayProofRecords,ok,ih]
  | @res F G v a b s ha hb ap bp ar br tail ih =>
    simp [records,replayProofRecords,applyProofRecord,clauseRefRead a ha,clauseRefRead b hb,ap,bp,ih]

theorem CompactEmission.replayRecords (p : CompactEmission n f g) :
    replayProofRecords n f p.records = some g := by
  induction p with
  | nil => rfl
  | @gate F G v a b fr ha hb ran tail ih =>
    have c := ran [(v,true),flip a,flip b] (by simp [ext])
    have vk := c (v,true) (by simp)
    have ak := c (flip a) (by simp)
    have bk := c (flip b) (by simp)
    simp only [flip] at ak bk
    simp [records,replayProofRecords,applyProofRecord,vk,ak,bk,ha,hb,checkFreshTrue fr,ih]
  | truth fr inside tail ih =>
    simp [records,replayProofRecords,applyProofRecord,inside,checkFreshTrue fr,ih]
  | batch t p ih => simp [records,replayAppend,t.replayRecords,ih]

end HittingXor.ER
