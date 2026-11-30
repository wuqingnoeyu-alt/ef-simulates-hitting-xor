import HittingXor.GateLocal
import HittingXor.SharedDescent

namespace HittingXor.ER

/-- Compose checked batches, preserving the syntactic context and freshness.
    This is the bridge from checked local cuts to a complete kernel object
    when the batches themselves are supplied. -/
inductive Emission : Cnf → Cnf → Type
  | nil {f} : Emission f f
  | gate {f g v a b} : fresh v f → a.1 ≠ v → b.1 ≠ v →
      Emission (ext v a b ++ f) g → Emission f g
  | truth {f g v} : fresh v f → Emission ([(v,true)] :: f) g → Emission f g
  | batch {f h g} : Trace f h → Emission h g → Emission f g

def Emission.cost : Emission f g → Nat
  | .nil => 0
  | .gate _ _ _ rest => 1 + rest.cost
  | .truth _ rest => 1 + rest.cost
  | .batch t rest => t.cost + rest.cost

def Emission.close (p : Emission f g) (q : Refutation g) : Refutation f :=
  match p with
  | .nil => q
  | .gate h ha hb rest => .gate h ha hb (rest.close q)
  | .truth h rest => .truth h (rest.close q)
  | .batch t rest => t.close (rest.close q)

theorem Emission.costExact (p : Emission f g) (q : Refutation g) :
    (p.close q).steps = p.cost + q.steps := by
  induction p with
  | nil => simp [close, cost]
  | gate _ _ _ _ ih => simp [close, cost, Refutation.steps, ih, Nat.add_assoc]
  | truth _ _ ih => simp [close, cost, Refutation.steps, ih, Nat.add_assoc]
  | batch t _ ih => simp [close, cost, Trace.closeSteps, ih, Nat.add_assoc]

/-- Every emitted proof arena retains the original clauses. -/
theorem Emission.keep (p : Emission f g) (c : Clause) (h : c ∈ f) : c ∈ g := by
  induction p with
  | nil => exact h
  | gate _ _ _ _ ih => exact ih (List.mem_append.mpr (Or.inr h))
  | truth _ _ ih => exact ih (List.mem_cons_of_mem _ h)
  | batch t _ ih => exact ih (t.keep _ h)

/-- Splice checked emissions without re-emitting their earlier steps. -/
def Emission.append (p : Emission f g) (q : Emission g h) : Emission f h :=
  match p with
  | .nil => q
  | .gate fr a b rest => .gate fr a b (rest.append q)
  | .truth fr rest => .truth fr (rest.append q)
  | .batch t rest => .batch t (rest.append q)

theorem Emission.costAppend (p : Emission f g) (q : Emission g h) :
    (p.append q).cost = p.cost+q.cost := by
  induction p with
  | nil => simp [append,cost]
  | gate _ _ _ _ ih => simp [append,cost,ih,Nat.add_assoc]
  | truth _ _ ih => simp [append,cost,ih,Nat.add_assoc]
  | batch _ _ ih => simp [append,cost,ih,Nat.add_assoc]

/-- In the emitted context, a cover and the linked-clause exclusion units
    suffice to construct the tail refutation, with one step per flat. -/
theorem finishEmission (p : Emission f g) (alternatives : List Nat)
    (cover : alternatives.map (fun a => (a,true)) ∈ g)
    (excluded : ∀ a ∈ alternatives, [(a,false)] ∈ g) :
    ∃ r : Refutation f, r.steps ≤ p.cost + alternatives.length := by
  obtain ⟨q,h⟩ := closeCover g alternatives cover excluded
  refine ⟨p.close q,?_⟩
  rw [Emission.costExact]
  omega

end HittingXor.ER
