import HittingXor.RankedProof
import HittingXor.MainBudgetBounds
import HittingXor.ExclusionBounds
import HittingXor.ProofStream

namespace HittingXor.ER

/-- Digits are least-significant first. The self-delimiting width tag
    uses a unary *bit width*, never the identifier's numeric value. -/
def namePayload : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, v => v.testBit 0 :: namePayload w (v/2)

def nameBits (v : Nat) : List Bool :=
  let w := v.log2+1
  unary w ++ namePayload w v

private theorem namePayloadLength (w v : Nat) : (namePayload w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [namePayload,ih]

theorem nameBitsLength (v : Nat) : (nameBits v).length = 2*(v.log2+1)+1 := by
  simp [nameBits,unary,namePayloadLength]
  omega

def readNamePayload : Nat → List Bool → Option (Nat × List Bool)
  | 0, bs => some (0,bs)
  | _+1, [] => none
  | w+1, b::bs =>
    (readNamePayload w bs).map (fun (v,rest) => (2*v+(if b then 1 else 0),rest))

def readName (bs : List Bool) : Option (Nat × List Bool) := do
  let (w,tail) ← readUnary bs
  readNamePayload w tail

private theorem payloadRoundTrip (w v : Nat) (h : v < 2^w) (tail : List Bool) :
    readNamePayload w (namePayload w v ++ tail) = some (v,tail) := by
  induction w generalizing v with
  | zero =>
    have zero : v = 0 := by simp at h; omega
    subst v
    rfl
  | succ w ih =>
    have small : v/2 < 2^w := by rw [Nat.pow_succ] at h; omega
    simp only [readNamePayload,namePayload,List.cons_append,ih _ small,Option.map_some]
    have bit : (if v.testBit 0 then 1 else 0) = v % 2 := by
      cases e : v.testBit 0
      · simpa [e] using (Nat.mod_two_eq_zero_iff_testBit_zero.mpr e).symm
      · simpa [e] using (Nat.mod_two_eq_one_iff_testBit_zero.mpr e).symm
    have hsum : 2*(v/2)+v%2 = v := Nat.div_add_mod v 2
    change some (2*(v/2)+(if v.testBit 0 then 1 else 0),tail) = some (v,tail)
    rw [bit,hsum]

theorem nameBitsRoundTrip (v : Nat) (tail : List Bool) :
    readName (nameBits v ++ tail) = some (v,tail) := by
  unfold nameBits readName
  rw [List.append_assoc,readUnaryAppend]
  exact payloadRoundTrip _ _ (Nat.lt_log2_self (n := v)) _

/-- Framing costs one leading bit per explicit record and a terminator.
    Encoded inputs store sparsely the true coefficient positions, the
    corresponding RHS bit, and the raw variable bound in binary. -/
def framed {α : Type} (emit : α → List Bool) : List α → List Bool
  | [] => [false]
  | a::as => (true :: emit a) ++ framed emit as

def cnfBits (f : Cnf) : List Bool := framed (framed (fun l : Lit => l.2 :: nameBits l.1)) f
def sparseRowBits (r : Affine.Equation) : List Bool :=
  r.rhs :: framed nameBits (Affine.coefficientNames r)
def flatsBits (flats : List Affine.System) : List Bool := framed (framed sparseRowBits) flats
def originalSparseBits (n : Nat) (f : Cnf) (flats : List Affine.System) : List Bool :=
  nameBits n ++ cnfBits f ++ flatsBits flats
def dictionaryBits (n : Nat) (ids : List Nat) : List Bool := nameBits n ++ framed nameBits ids

private theorem framedLower {α : Type} (emit : α → List Bool) (xs : List α) :
    xs.length+1 ≤ (framed emit xs).length := by
  induction xs with
  | nil => simp [framed]
  | cons a as ih =>
    simp only [framed,List.length_append,List.length_cons]
    omega

private theorem framedContains {α : Type} {emit : α → List Bool} {xs : List α}
    {a : α} (h : a ∈ xs) : (emit a).length ≤ (framed emit xs).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [framed,List.length_append,List.length_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have t := ih hm
      omega

private theorem framedAll {α : Type} {β : Type} (emit : α → List Bool) (names : α → List β)
    (xs : List α) (bound : ∀ a ∈ xs, (names a).length ≤ (emit a).length) :
    (xs.flatMap names).length ≤ (framed emit xs).length := by
  induction xs with
  | nil => simp [framed]
  | cons a as ih =>
    have h := bound a (List.mem_cons_self ..)
    have t := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,framed,List.length_append,List.length_cons]
    omega

private theorem framedUpper {α : Type} (emit : α → List Bool) (xs : List α) (lim : Nat)
    (bound : ∀ a ∈ xs, (emit a).length ≤ lim) :
    (framed emit xs).length ≤ xs.length*(lim+1)+1 := by
  induction xs with
  | nil => simp [framed]
  | cons a as ih =>
    have h := bound a (List.mem_cons_self ..)
    have t := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    simp only [framed,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem namedOccurrencesInSource (n : Nat) (f : Cnf) (flats : List Affine.System) :
    (Affine.namedOccurrences f flats).length ≤ (originalSparseBits n f flats).length := by
  have c : (f.flatMap (fun c => c.map Prod.fst)).length ≤ (cnfBits f).length := by
    apply framedAll
    intro row _
    rw [List.length_map]
    have b := framedLower (fun l : Lit => l.2 :: nameBits l.1) row
    omega
  have b : (flats.flatMap (fun a => a.flatMap Affine.coefficientNames)).length ≤ (flatsBits flats).length := by
    apply framedAll
    intro rows _
    apply framedAll
    intro r _
    have lo := framedLower nameBits (Affine.coefficientNames r)
    simp only [sparseRowBits,List.length_cons]
    omega
  simp only [Affine.namedOccurrences,originalSparseBits,List.length_append]
  omega

private theorem capFromRows {flats : List Affine.System} {size : Nat} (pos : 0 < size)
    (b : ∀ a ∈ flats, a.length ≤ size) : rectangleCap flats ≤ size := by
  induction flats with
  | nil => exact Nat.succ_le_of_lt pos
  | cons a as ih =>
    apply Nat.max_le.mpr
    exact ⟨b a (List.mem_cons_self ..),ih (fun a ha => b a (List.mem_cons_of_mem _ ha))⟩

theorem sourceDimensions (n : Nat) (f : Cnf) (flats : List Affine.System) :
    let L := (originalSparseBits n f flats).length
    0 < L ∧ f.length ≤ L ∧ flats.length ≤ L ∧ rectangleCap flats ≤ L ∧
      (Affine.activeIds n (Affine.namedLive f flats)).length ≤ L ∧
      (∀ c ∈ f, c.length ≤ L) := by
  intro L
  have global : L = (nameBits n).length+(cnfBits f).length+(flatsBits flats).length := by
    simp [L,originalSparseBits,Nat.add_assoc]
  have cnf := framedLower (framed (fun l : Lit => l.2 :: nameBits l.1)) f
  have fb := framedLower (framed sparseRowBits) flats
  change f.length+1 ≤ (cnfBits f).length at cnf
  have pos : 0 < L := by omega
  have inFlats (a : Affine.System) (h : a ∈ flats) : a.length ≤ L := by
    have size := framedLower sparseRowBits a
    have total := framedContains (emit := framed sparseRowBits) h
    change _ ≤ (flatsBits flats).length at total
    omega
  refine ⟨pos,by omega,?_,capFromRows pos inFlats,
    Nat.le_trans Affine.namedWidth (namedOccurrencesInSource n f flats),?_⟩
  · change flats.length+1 ≤ (flatsBits flats).length at fb
    omega
  · intro c hc
    have sz := framedLower (fun l : Lit => l.2 :: nameBits l.1) c
    have inside := framedContains (emit := framed (fun l : Lit => l.2 :: nameBits l.1)) hc
    change _ ≤ (cnfBits f).length at inside
    omega

theorem sourceDictionaryBound (n : Nat) (f : Cnf) (flats : List Affine.System) :
    let L := (originalSparseBits n f flats).length
    let ids := Affine.activeIds n (Affine.namedLive f flats)
    (dictionaryBits n ids).length ≤ 4*L^2 := by
  intro L ids
  obtain ⟨pos,_,_,_,idsLen,_⟩ := sourceDimensions n f flats
  have header : (nameBits n).length ≤ L := by simp [L,originalSparseBits]
  have perName (i : Nat) (h : i ∈ ids) : (nameBits i).length ≤ L := by
    have r : i < n := List.mem_range.mp (List.mem_filter.mp h).1
    have logs : i.log2 ≤ n.log2 := by
      by_cases e : i = 0
      · simp [e]
      · exact (Nat.le_log2 (show n ≠ 0 by omega)).mpr
          (Nat.le_trans (Nat.log2_self_le e) (Nat.le_of_lt r))
    have ord : (nameBits i).length ≤ (nameBits n).length := by
      rw [nameBitsLength,nameBitsLength]
      omega
    exact Nat.le_trans ord header
  have tail := framedUpper nameBits ids L perName
  have sq := Nat.mul_le_mul_right (L+1) idsLen
  have scale : L ≤ L^2 := by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide))
  simp only [dictionaryBits,List.length_append]
  change ids.length*(L+1) ≤ L*(L+1) at sq
  rw [Nat.mul_add L,Nat.mul_one,← Nat.pow_two] at sq
  omega


/-- The framing reader stops at the first list terminator. Fuel bounds
    the number of records, independently of the magnitude of their IDs. -/
def readFramed {α : Type} (read : List Bool → Option (α × List Bool)) :
    Nat → List Bool → Option (List α × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false::rest => some ([],rest)
  | fuel+1, true::rest => do
    let (a,more) ← read rest
    let (as,tail) ← readFramed read fuel more
    pure (a::as,tail)

theorem readFramedRoundTrip {α : Type} (emit : α → List Bool)
    (read : List Bool → Option (α × List Bool))
    (one : ∀ a tail, read (emit a ++ tail) = some (a,tail))
    (xs : List α) (tail : List Bool) (fuel : Nat) (enough : xs.length < fuel) :
    readFramed read fuel (framed emit xs ++ tail) = some (xs,tail) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => rfl
  | cons a as ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp only [framed,List.append_assoc,List.cons_append,readFramed,one]
      change (do
        let (more,last) ← readFramed read fuel (framed emit as ++ tail)
        pure (a::more,last)) = some (a::as,tail)
      rw [ih fuel (by simp at enough; omega)]
      rfl

def readDictionary (fuel : Nat) (bits : List Bool) : Option ((Nat × List Nat) × List Bool) := do
  let (n,more) ← readName bits
  let (ids,rest) ← readFramed readName fuel more
  pure ((n,ids),rest)

theorem dictionaryRoundTrip (n : Nat) (ids : List Nat) (tail : List Bool)
    (fuel : Nat) (enough : ids.length < fuel) :
    readDictionary fuel (dictionaryBits n ids ++ tail) = some ((n,ids),tail) := by
  unfold readDictionary dictionaryBits
  rw [List.append_assoc,nameBitsRoundTrip]
  change (do
    let (js,last) ← readFramed readName fuel (framed nameBits ids ++ tail)
    pure ((n,js),last)) = some ((n,ids),tail)
  rw [readFramedRoundTrip nameBits readName nameBitsRoundTrip _ _ _ enough]
  rfl

/-- Decode the dictionary, arena and opcodes, and replay operations against
    the original CNF ranked by the recovered dictionary. -/
def replaySparsePackage (original : Cnf) (bits : List Bool) :
    Option (Nat × List Nat × Nat × Cnf) := do
  let ((n,ids),payload) ← readDictionary (bits.length+1) bits
  let (arena,ops) ← readName payload
  let records ← readProofRecords (2*arena+1) (ops.length+1) ops
  let source := original.map (fun c => c.map (Affine.rankLit ids))
  let out ← replayProofRecords arena (source.map (compact arena)) records
  pure (n,ids,arena,out)

theorem replaySparseRoundTrip (n : Nat) (ids : List Nat) (original : Cnf)
    (p : CompactEmission arena
      ((original.map (fun c => c.map (Affine.rankLit ids))).map (compact arena)) out) :
    replaySparsePackage original (dictionaryBits n ids ++ nameBits arena ++ p.bits) =
      some (n,ids,arena,out) := by
  have enough : ids.length < (dictionaryBits n ids ++ nameBits arena ++ p.bits).length+1 := by
    have bound := framedLower nameBits ids
    simp only [dictionaryBits,List.length_append]
    omega
  unfold replaySparsePackage
  rw [List.append_assoc (dictionaryBits n ids) (nameBits arena) p.bits,
    dictionaryRoundTrip _ _ _ _ (by simpa only [List.append_assoc] using enough)]
  simp [nameBitsRoundTrip,p.recordsRoundTrip,← List.map_map]
  rw [p.replayRecords]
  rfl

private theorem rankedRows {n : Nat} {f : Cnf} (cert : Affine.Certificate n f) :
    (Affine.rankNamedCertificate cert).flats.length = cert.flats.length := by
  change (cert.flats.map _).length = cert.flats.length
  simp

private theorem capAfterRank (n : Nat) (live : Nat → Bool) (flats : List Affine.System) :
    rectangleCap (flats.map (List.map (Affine.activeRow n live))) = rectangleCap flats := by
  induction flats with
  | nil => rfl
  | cons a as ih =>
    change max (a.map (Affine.activeRow n live)).length
      (rectangleCap (as.map (List.map (Affine.activeRow n live)))) = max a.length (rectangleCap as)
    rw [List.length_map,ih]

private theorem rankedCap {n : Nat} {f : Cnf} (cert : Affine.Certificate n f) :
    rectangleCap (Affine.rankNamedCertificate cert).flats = rectangleCap cert.flats :=
  capAfterRank n _ _

private theorem stepAndArenaBounds {L n b q : Nat} (flats : List Affine.System) (pos : 0 < L)
    (hn : n ≤ L) (hk : flats.length ≤ L) (hc : rectangleCap flats ≤ L)
    (hb : b ≤ flats.length*L) (hq : q ≤ flats.length*flats.length+b) :
    n+exclusionArena n flats.length (rectangleCap flats) b q+certificateMainArena flats n ≤
        65536*L^6 ∧
    exclusionBudget n flats.length (rectangleCap flats) b q L+
        certificateMainCost flats n+flats.length ≤ 274877906944*L^11 := by
  have hm : b ≤ L^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans hb (Nat.mul_le_mul_right L hk)
  have hkk : flats.length*flats.length ≤ L^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hk hk
  have hv := exclusionArenaPolynomial pos hn hk hc hm (show q ≤ 2*L^2 by omega)
  have hs := exclusionBudgetPolynomial pos hn hk hc (Nat.le_refl L) hb hq
  have mv := certificateMainArenaPolynomial pos hn hk hc
  have ms := certificateMainCostPolynomial pos hn hk hc
  have w1 : L ≤ L^6 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 6 by decide)
  have w2 : L ≤ L^11 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 11 by decide)
  have w3 := Nat.pow_le_pow_right pos (show 10 ≤ 11 by decide)
  constructor <;> omega

private theorem factorMuls (a b x y : Nat) : (a*x)*(b*y) = (a*b)*(x*y) := by
  calc
    _ = a*(x*(b*y)) := Nat.mul_assoc _ _ _
    _ = a*(b*(x*y)) := congrArg (a*·) (Nat.mul_left_comm _ _ _)
    _ = _ := (Nat.mul_assoc _ _ _).symm

private theorem recordPolynomial {L : Nat} (pos : 0 < L) :
    recordLimit (65536*L^6) (1099511627776*L^11) ≤ 8796093022208*L^12 := by
  have v : (2*(65536*L^6)+3) ≤ 131075*L^6 := by
    have one : 1 ≤ L^6 := Nat.pow_pos pos
    omega
  have w : (65536*L^6+2) ≤ 65538*L^6 := by
    have one : 1 ≤ L^6 := Nat.pow_pos pos
    omega
  have pair := Nat.mul_le_mul v w
  have form : (131075*L^6)*(65538*L^6) = 8590393350*L^12 := by
    rw [show 12 = 6+6 by decide,Nat.pow_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [form] at pair
  have pow := Nat.pow_le_pow_right pos (show 11 ≤ 12 by decide)
  have one : 1 ≤ L^12 := Nat.pow_pos pos
  unfold recordLimit
  omega

set_option maxHeartbeats 800000 in
/-- Fully quantified encoded-size theorem. Input dimensions are derived
    from the actual sparse bitstream, not imposed as extra certificate
    fields. The dictionary carries the original bound and names in binary,
    and identifies the compact proof with the ranked input CNF. -/
theorem affineSparsePolynomialRefutation (cert : Affine.Certificate n original)
    (bounded : Bounded n original) :
    let L := (originalSparseBits n original cert.flats).length
    let ids := Affine.activeIds n (Affine.namedLive original cert.flats)
    let source := original.map (fun c => c.map (Affine.rankLit ids))
    ∃ arena out, ∃ p : CompactEmission arena (source.map (compact arena)) out,
      [] ∈ out ∧
      (dictionaryBits n ids ++ nameBits arena ++ p.bits).length ≤ 2^84*L^23 ∧
      (∀ {i j}, Affine.expandName n ids i = Affine.expandName n ids j → i = j) ∧
      renameCnf (Affine.expandName n ids) source = original ∧
      replaySparsePackage original (dictionaryBits n ids ++ nameBits arena ++ p.bits) =
        some (n,ids,arena,out) ∧
      Nonempty (Refutation original) := by
  intro L ids source
  obtain ⟨pos,cnf,len,cap,idx,width⟩ := sourceDimensions n original cert.flats
  change 0 < L at pos
  change original.length ≤ L at cnf
  change cert.flats.length ≤ L at len
  change rectangleCap cert.flats ≤ L at cap
  change ids.length ≤ L at idx
  change ∀ c ∈ original, c.length ≤ L at width
  let ranked := Affine.rankNamedCertificate cert
  obtain ⟨_,b,q,hb,hq,arena,out,p,empty,av,bc⟩ :=
    emitRankedAffineCompactBits cert bounded L width
  let v := ids.length+exclusionArena ids.length ranked.flats.length
    (rectangleCap ranked.flats) b q+certificateMainArena ranked.flats ids.length
  let s := exclusionBudget ids.length ranked.flats.length (rectangleCap ranked.flats) b q L+
    certificateMainCost ranked.flats ids.length+ranked.flats.length
  change arena ≤ v at av
  change p.bits.length ≤ (3*s)*recordLimit v (original.length+3*s) at bc
  have len' : ranked.flats.length ≤ L := by simpa [ranked,rankedRows] using len
  have cap' : rectangleCap ranked.flats ≤ L := by simpa [ranked,rankedCap] using cap
  obtain ⟨hv,hs⟩ := stepAndArenaBounds ranked.flats pos idx len' cap' hb hq
  change v ≤ 65536*L^6 at hv
  change s ≤ 274877906944*L^11 at hs
  have pow11 : L ≤ L^11 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 11 by decide)
  have hr : original.length+3*s ≤ 1099511627776*L^11 := by omega
  have rp := Nat.le_trans (recordLimitMono hv hr) (recordPolynomial pos)
  have bp := Nat.le_trans bc (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) rp)
  have coef : 3*274877906944*8796093022208 = 7253554917687775048237056 := by decide
  have converted : (3*(274877906944*L^11))*(8796093022208*L^12) =
      7253554917687775048237056*L^23 := by
    rw [← Nat.mul_assoc 3 274877906944, factorMuls, coef, ← Nat.pow_add]
  rw [converted] at bp
  have db := sourceDictionaryBound n original cert.flats
  change (dictionaryBits n ids).length ≤ 4*L^2 at db
  have ab : (nameBits arena).length ≤ 131075*L^6 := by
    rw [nameBitsLength]
    have l := Nat.log2_le_self arena
    have one : 1 ≤ L^6 := Nat.pow_pos pos
    omega
  have p2 := Nat.pow_le_pow_right pos (show 2 ≤ 23 by decide)
  have p6 := Nat.pow_le_pow_right pos (show 6 ≤ 23 by decide)
  have btotal : (dictionaryBits n ids ++ nameBits arena ++ p.bits).length ≤ 2^84*L^23 := by
    simp only [List.length_append]
    rw [show 2^84 = (19342813113834066795298816 : Nat) by decide]
    omega
  have unique : ids.Nodup := (List.filter_sublist _).nodup (List.nodup_range n)
  have below : ∀ i ∈ ids, i < n := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  exact ⟨arena,out,p,empty,btotal,Affine.expandInjective unique below,
    Affine.expandRankedCnf bounded,replaySparseRoundTrip n ids original p,
    emitOriginalNames cert bounded L width⟩

/-- A large sparse ID does not grow a unary field. -/
theorem billionNameBits : (nameBits 1000000000).length = 61 := by
  rw [nameBitsLength]
  have low : 29 ≤ (1000000000 : Nat).log2 :=
    (Nat.le_log2 (show (1000000000 : Nat) ≠ 0 by decide)).mpr (by decide)
  have high : (1000000000 : Nat).log2 < 30 :=
    (Nat.log2_lt (show (1000000000 : Nat) ≠ 0 by decide)).mpr (by decide)
  omega

end HittingXor.ER
