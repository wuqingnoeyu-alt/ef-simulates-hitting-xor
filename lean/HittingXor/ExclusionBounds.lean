import HittingXor.CertificateProof
namespace HittingXor.ER

private theorem mono {L a c d t e : Nat}
    (h : a ≤ c * L^d) (base : 0 < L) (coef : c ≤ t) (degree : d ≤ e) :
    a ≤ t * L^e :=
  Nat.le_trans h (Nat.mul_le_mul coef (Nat.pow_le_pow_right base degree))

private theorem monomialMul {L a b c d e f : Nat}
    (ha : a ≤ c * L^d) (hb : b ≤ e * L^f) :
    a*b ≤ (c*e)*L^(d+f) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul ha hb) (by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.le_refl])

private theorem monomialAdd {L a b c d e : Nat}
    (ha : a ≤ c * L^d) (hb : b ≤ e * L^d) :
    a+b ≤ (c+e)*L^d := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

private theorem liftConst (L c : Nat) : c ≤ c*L^0 := by simp
private theorem basis (L : Nat) : L ≤ 1*L^1 := by simp

theorem exclusionBudgetPolynomial {L n k cap b q M : Nat} (pos : 0 < L)
    (hn : n ≤ L) (hk : k ≤ L) (hc : cap ≤ L) (hm : M ≤ L)
    (hb : b ≤ k*M) (hq : q ≤ k*k+b) :
    exclusionBudget n k cap b q M ≤ 524288*L^11 := by
  have hn : n ≤ 1*L^1 := by simpa using hn
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hc
  have hM : M ≤ 1*L^1 := by simpa using hm
  have hb : b ≤ 1*L^2 := Nat.le_trans hb (monomialMul hk hM)
  have hq : q ≤ 2*L^2 := Nat.le_trans hq (monomialAdd (monomialMul hk hk) hb)
  unfold exclusionBudget
  have h1 : (k+b) ≤ 2*L^2 := monomialAdd (mono hk pos (Nat.le_refl _) (show 1 ≤ 2 by decide)) hb
  have h2 : ((k+b)*cap) ≤ 2*L^3 := monomialMul h1 hcap
  let rows := ((k+b)*cap)
  have hrows : rows ≤ 2*L^3 := h2
  have h3 : (rows+1) ≤ 3*L^3 := monomialAdd hrows (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 3 by decide))
  have h4 : (q*(rows+1)) ≤ 6*L^5 := monomialMul hq h3
  have h5 : (rows+(q*(rows+1))) ≤ 8*L^5 := monomialAdd (mono hrows pos (Nat.le_refl _) (show 3 ≤ 5 by decide)) h4
  let lanes := (rows+(q*(rows+1)))
  have hlanes : lanes ≤ 8*L^5 := h5
  have h6 : (rows+2) ≤ 4*L^3 := monomialAdd hrows (mono (liftConst L 2) pos (Nat.le_refl _) (show 0 ≤ 3 by decide))
  have h7 : (q*(rows+2)) ≤ 8*L^5 := monomialMul hq h6
  let rules := (q*(rows+2))
  have hrules : rules ≤ 8*L^5 := h7
  have h8 : (5*lanes) ≤ 40*L^5 := monomialMul (liftConst L 5) hlanes
  have h9 : (n*(5*lanes)) ≤ 40*L^6 := monomialMul hn h8
  have h10 : (k*cap) ≤ 1*L^2 := monomialMul hk hcap
  have h11 : ((n*(5*lanes))+(k*cap)) ≤ 41*L^6 := monomialAdd h9 (mono h10 pos (Nat.le_refl _) (show 2 ≤ 6 by decide))
  let arenaCharge := ((n*(5*lanes))+(k*cap))
  have harenaCharge : arenaCharge ≤ 41*L^6 := h11
  have h12 : (35*lanes) ≤ 280*L^5 := monomialMul (liftConst L 35) hlanes
  have h13 : ((35*lanes)+21) ≤ 301*L^5 := monomialAdd h12 (mono (liftConst L 21) pos (Nat.le_refl _) (show 0 ≤ 5 by decide))
  have h14 : (128*((35*lanes)+21)) ≤ 38528*L^5 := monomialMul (liftConst L 128) h13
  have h15 : (rules*(128*((35*lanes)+21))) ≤ 308224*L^10 := monomialMul hrules h14
  have h16 : (35*lanes) ≤ 280*L^5 := monomialMul (liftConst L 35) hlanes
  have h17 : ((35*lanes)+18) ≤ 298*L^5 := monomialAdd h16 (mono (liftConst L 18) pos (Nat.le_refl _) (show 0 ≤ 5 by decide))
  have h18 : (8*((35*lanes)+18)) ≤ 2384*L^5 := monomialMul (liftConst L 8) h17
  have h19 : (b*(8*((35*lanes)+18))) ≤ 2384*L^7 := monomialMul hb h18
  have h20 : ((rules*(128*((35*lanes)+21)))+(b*(8*((35*lanes)+18)))) ≤ 310608*L^10 := monomialAdd h15 (mono h19 pos (Nat.le_refl _) (show 7 ≤ 10 by decide))
  have h21 : (n*((rules*(128*((35*lanes)+21)))+(b*(8*((35*lanes)+18))))) ≤ 310608*L^11 := monomialMul hn h20
  let decisions := (n*((rules*(128*((35*lanes)+21)))+(b*(8*((35*lanes)+18)))))
  have hdecisions : decisions ≤ 310608*L^11 := h21
  have h22 : (8*rules) ≤ 64*L^5 := monomialMul (liftConst L 8) hrules
  have h23 : (2*b) ≤ 2*L^2 := monomialMul (liftConst L 2) hb
  have h24 : ((8*rules)+(2*b)) ≤ 66*L^5 := monomialAdd h22 (mono h23 pos (Nat.le_refl _) (show 2 ≤ 5 by decide))
  have h25 : (((8*rules)+(2*b))+decisions) ≤ 310674*L^11 := monomialAdd (mono h24 pos (Nat.le_refl _) (show 5 ≤ 11 by decide)) hdecisions
  have h26 : (cap+1) ≤ 2*L^1 := monomialAdd hcap (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))
  have h27 : (cap*(cap+1)) ≤ 2*L^2 := monomialMul hcap h26
  have h28 : (k*(cap*(cap+1))) ≤ 2*L^3 := monomialMul hk h27
  have h29 : ((((8*rules)+(2*b))+decisions)+(k*(cap*(cap+1)))) ≤ 310676*L^11 := monomialAdd h25 (mono h28 pos (Nat.le_refl _) (show 3 ≤ 11 by decide))
  have h30 : (25*rows) ≤ 50*L^3 := monomialMul (liftConst L 25) hrows
  have h31 : ((25*rows)+2) ≤ 52*L^3 := monomialAdd h30 (mono (liftConst L 2) pos (Nat.le_refl _) (show 0 ≤ 3 by decide))
  have h32 : (q*((25*rows)+2)) ≤ 104*L^5 := monomialMul hq h31
  have h33 : (((((8*rules)+(2*b))+decisions)+(k*(cap*(cap+1))))+(q*((25*rows)+2))) ≤ 310780*L^11 := monomialAdd h29 (mono h32 pos (Nat.le_refl _) (show 5 ≤ 11 by decide))
  let carry := (((((8*rules)+(2*b))+decisions)+(k*(cap*(cap+1))))+(q*((25*rows)+2)))
  have hcarry : carry ≤ 310780*L^11 := h33
  have h34 : (4+arenaCharge) ≤ 45*L^6 := monomialAdd (mono (liftConst L 4) pos (Nat.le_refl _) (show 0 ≤ 6 by decide)) harenaCharge
  have h35 : ((4+arenaCharge)+carry) ≤ 310825*L^11 := monomialAdd (mono h34 pos (Nat.le_refl _) (show 6 ≤ 11 by decide)) hcarry
  have h36 : (4*M) ≤ 4*L^1 := monomialMul (liftConst L 4) hM
  have h37 : ((4*M)+1) ≤ 5*L^1 := monomialAdd h36 (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 1 by decide))
  have h38 : (k*((4*M)+1)) ≤ 5*L^2 := monomialMul hk h37
  have h39 : (((4+arenaCharge)+carry)+(k*((4*M)+1))) ≤ 310830*L^11 := monomialAdd h35 (mono h38 pos (Nat.le_refl _) (show 2 ≤ 11 by decide))
  exact mono h39 pos (by decide) (by decide)

theorem exclusionArenaPolynomial {L n k cap b q : Nat} (pos : 0 < L)
    (hn : n ≤ L) (hk : k ≤ L) (hc : cap ≤ L)
    (hb : b ≤ L^2) (hq : q ≤ 2*L^2) :
    exclusionArena n k cap b q ≤ 44*L^6 := by
  have hn : n ≤ 1*L^1 := by simpa using hn
  have hk : k ≤ 1*L^1 := by simpa using hk
  have hcap : cap ≤ 1*L^1 := by simpa using hc
  have hb : b ≤ 1*L^2 := by simpa using hb
  unfold exclusionArena
  have h40 : (k+b) ≤ 2*L^2 := monomialAdd (mono hk pos (Nat.le_refl _) (show 1 ≤ 2 by decide)) hb
  have h41 : ((k+b)*cap) ≤ 2*L^3 := monomialMul h40 hcap
  let rows := ((k+b)*cap)
  have hrows : rows ≤ 2*L^3 := h41
  have h42 : (rows+1) ≤ 3*L^3 := monomialAdd hrows (mono (liftConst L 1) pos (Nat.le_refl _) (show 0 ≤ 3 by decide))
  have h43 : (q*(rows+1)) ≤ 6*L^5 := monomialMul hq h42
  have h44 : (rows+(q*(rows+1))) ≤ 8*L^5 := monomialAdd (mono hrows pos (Nat.le_refl _) (show 3 ≤ 5 by decide)) h43
  let lanes := (rows+(q*(rows+1)))
  have hlanes : lanes ≤ 8*L^5 := h44
  have h45 : (5*lanes) ≤ 40*L^5 := monomialMul (liftConst L 5) hlanes
  have h46 : (n*(5*lanes)) ≤ 40*L^6 := monomialMul hn h45
  have h47 : (2+(n*(5*lanes))) ≤ 42*L^6 := monomialAdd (mono (liftConst L 2) pos (Nat.le_refl _) (show 0 ≤ 6 by decide)) h46
  have h48 : (k*cap) ≤ 1*L^2 := monomialMul hk hcap
  have h49 : ((2+(n*(5*lanes)))+(k*cap)) ≤ 43*L^6 := monomialAdd h47 (mono h48 pos (Nat.le_refl _) (show 2 ≤ 6 by decide))
  exact mono h49 pos (by decide) (by decide)
end HittingXor.ER
