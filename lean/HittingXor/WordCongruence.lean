import HittingXor.PrefixWords
import HittingXor.TwinGates

namespace HittingXor.ER

/-- Two ordered wire vectors agree on corresponding physical positions. -/
inductive AlignedWires (R : α → β → Prop) : List α → List β → Prop
  | nil : AlignedWires R [] []
  | cons {a b as bs} : R a b → AlignedWires R as bs → AlignedWires R (a::as) (b::bs)

theorem AlignedWires.map {R : α → β → Prop} {S : γ → δ → Prop}
    (p : AlignedWires R xs ys) (l : α → γ) (r : β → δ)
    (h : ∀ a b, R a b → S (l a) (r b)) :
    AlignedWires S (xs.map l) (ys.map r) := by
  induction p with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (h _ _ hd) ih

theorem AlignedWires.mono {R S : α → β → Prop}
    (p : AlignedWires R xs ys) (imp : ∀ x y, R x y → S x y) :
    AlignedWires S xs ys := by
  induction p with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (imp _ _ hd) ih

private theorem partDefs {f : Cnf} (p : Circuit a b) (q : Circuit b c)
    (all : ∀ d ∈ (p.thenDo q).output [], d ∈ f) :
    (∀ d ∈ p.output [], d ∈ f) ∧ (∀ d ∈ q.output [], d ∈ f) := by
  have whole (d : Clause) (h : d ∈ q.output (p.output [])) : d ∈ f :=
    all d ((p.outputThen q []).symm ▸ h)
  exact ⟨fun d hd => whole d (q.keep _ d hd),
    q.outputSub (p.output []) [] f whole (by simp)⟩

private theorem columnCongruence (a b c : Fin n) (x y z : Fin m)
    (conds : Clause) (rho : Valuation) (fixed : ∀ l ∈ conds, rho l.1 = !l.2)
    (fresh : ∀ l ∈ conds, l.1 < n ∧ l.1 < m)
    (one : GuardedWireEq f conds a.val x.val) (two : GuardedWireEq f conds b.val y.val)
    (three : GuardedWireEq f conds c.val z.val) :
    let wl := wordColumnInputs a b c
    let wr := wordColumnInputs x y z
    let left := posAdder.instantiate wl
    let right := posAdder.instantiate wr
    (∀ d ∈ left.circuit.output [], d ∈ f) →
    (∀ d ∈ right.circuit.output [], d ∈ f) →
    ∃ g, ∃ t : Trace f g,
      GuardedWireEq g conds (left.outputWires 12).val (right.outputWires 12).val ∧
      GuardedWireEq g conds (left.outputWires 13).val (right.outputWires 13).val ∧
      t.cost ≤ (2*((3*(conds.length+3)+3)*16)+1)*11 := by
  dsimp only
  intro hasL hasR
  let wl := wordColumnInputs a b c
  let wr := wordColumnInputs x y z
  let left := posAdder.instantiate wl
  let right := posAdder.instantiate wr
  have lr : posAdder.Realized f left.ids :=
    (posAdder.instantiateRealized wl []).mono hasL
  have rr : posAdder.Realized f right.ids :=
    (posAdder.instantiateRealized wr []).mono hasR
  have hx (j : Nat) (hj : j < 14) (hn : 3 ≤ j) (l : Lit) (hl : l ∈ conds) :
      l.1 ≠ left.ids j ∧ l.1 ≠ right.ids j := by
    have le1 := posAdder.instantiateFreshOutput wl ⟨j,hj⟩ hn
    have le2 := posAdder.instantiateFreshOutput wr ⟨j,hj⟩ hn
    have b1 : n ≤ left.ids j := by simpa [Instance.ids,hj] using le1
    have b2 : m ≤ right.ids j := by simpa [Instance.ids,hj] using le2
    obtain ⟨h1,h2⟩ := fresh l hl
    omega
  have initial (j : Nat) (hj : j < 3) : GuardedWireEq f conds (left.ids j) (right.ids j) := by
    have h : j < 14 := by omega
    rw [show left.ids j = (wl ⟨j,hj⟩).val by
          simp only [Instance.ids,h,dif_pos]; exact posAdder.instantiateOldOutput wl ⟨j,h⟩ hj,
        show right.ids j = (wr ⟨j,hj⟩).val by
          simp only [Instance.ids,h,dif_pos]; exact posAdder.instantiateOldOutput wr ⟨j,h⟩ hj]
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl
    · exact one
    · exact two
    · exact three
  obtain ⟨g,t,rel,cost⟩ := posAdder.existingCongruence left.ids right.ids conds lr rr
    (fun j hn hj => hx j hj hn) rho fixed initial
  exact ⟨g,t,rel 12 (by decide),rel 13 (by decide),cost⟩

/-- Transport input equality through two already instantiated real
    ripple adders. Each column uses the actual next carry. The relation
    compares unequal arenas and also allows aliasing an input twice. -/
theorem emitWordCongruence (xs : List (Fin n × Fin n)) (ys : List (Fin m × Fin m))
    (cx : Fin n) (cy : Fin m) (conds : Clause) (rho : Valuation)
    (fixed : ∀ l ∈ conds, rho l.1 = !l.2)
    (fresh : ∀ l ∈ conds, l.1 < n ∧ l.1 < m)
    (first : GuardedWireEq f conds cx.val cy.val)
    (inputs : AlignedWires (fun (a : Fin n × Fin n) (b : Fin m × Fin m) =>
      GuardedWireEq f conds a.1.val b.1.val ∧ GuardedWireEq f conds a.2.val b.2.val) xs ys) :
    let p := buildWord xs cx
    let q := buildWord ys cy
    (∀ d ∈ p.circuit.output [], d ∈ f) →
    (∀ d ∈ q.circuit.output [], d ∈ f) →
    ∃ g, ∃ t : Trace f g,
      AlignedWires (fun (a : Fin p.finish) (b : Fin q.finish) => GuardedWireEq g conds a.val b.val)
        p.sum q.sum ∧ GuardedWireEq g conds p.carry.val q.carry.val ∧
      t.cost ≤ ((2*((3*(conds.length+3)+3)*16)+1)*11)*xs.length := by
  cases inputs with
  | nil =>
    rw [buildWord,buildWord]
    dsimp only
    intro _ _
    exact ⟨f,.nil,.nil,first,by simp [Trace.cost]⟩
  | @cons a b l r heads tails =>
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    rw [buildWord,buildWord]
    dsimp only
    intro hasP hasQ
    let L := posAdder.instantiate (wordColumnInputs a₁ a₂ cx)
    let R := posAdder.instantiate (wordColumnInputs b₁ b₂ cy)
    have nL : n ≤ L.finish := by have h : L.finish = n+11 := wordColumnSize _; omega
    have mR : m ≤ R.finish := by have h : R.finish = m+11 := wordColumnSize _; omega
    let l' := l.map (fun a => (wordUp nL a.1,wordUp nL a.2))
    let r' := r.map (fun a => (wordUp mR a.1,wordUp mR a.2))
    let p := buildWord l' (L.outputWires 13)
    let q := buildWord r' (R.outputWires 13)
    obtain ⟨gateP,restP⟩ := partDefs L.circuit p.circuit hasP
    obtain ⟨gateQ,restQ⟩ := partDefs R.circuit q.circuit hasQ
    obtain ⟨mid,t,sum,carry,cost⟩ := columnCongruence a₁ a₂ cx b₁ b₂ cy
      conds rho fixed fresh heads.1 heads.2 first gateP gateQ
    have next : AlignedWires (fun (x : Fin L.finish × Fin L.finish) (y : Fin R.finish × Fin R.finish) =>
        GuardedWireEq mid conds x.1.val y.1.val ∧ GuardedWireEq mid conds x.2.val y.2.val) l' r' :=
      tails.map (fun a => (wordUp nL a.1,wordUp nL a.2))
      (fun a => (wordUp mR a.1,wordUp mR a.2))
      (fun x y hx => And.intro (hx.1.keep t) (hx.2.keep t))
    obtain ⟨g,u,all,last,uc⟩ := emitWordCongruence l' r' (L.outputWires 13) (R.outputWires 13)
      conds rho fixed (fun x hx => ⟨Nat.lt_of_lt_of_le (fresh x hx).1 nL,
        Nat.lt_of_lt_of_le (fresh x hx).2 mR⟩) carry next
        (fun d hd => t.keep _ (restP d hd)) (fun d hd => t.keep _ (restQ d hd))
    refine ⟨g,t.thenDo u,.cons (sum.keep u) all,last,?_⟩
    rw [Trace.costThen]
    simp only [l',List.length_map] at uc
    let bound := (2*((3*(conds.length+3)+3)*16)+1)*11
    change t.cost ≤ bound at cost
    change u.cost ≤ bound*l.length at uc
    change t.cost+u.cost ≤ bound*(l.length+1)
    rw [Nat.mul_add bound l.length 1,Nat.mul_one]
    omega
termination_by xs.length
decreasing_by simp_wf <;> simp_all [l']

end HittingXor.ER
