import HittingXor.SaturationGates
import HittingXor.ProjectionLinks

namespace HittingXor.ER

/-- The actual left cap flag is the selector. Each earlier flag is an
    output of the attached comparator, not a Boolean chosen by the proof.
    This step assumes neither child's cap unit and adds no selector gates. -/
theorem emitAdaptiveCapEdge (w : Fin 8 → Nat) (parent next : Nat)
    (links : [(w 1,true),(w 2,false),(w 3,false),(w 4,true)] ∈ f)
    (noWrap : [(w 1,false)] ∈ f)
    (parentSame : [(w 4,false),(parent,true)] ∈ f)
    (onLeft : [(w 2,true),(next,false),(w 2,true)] ∈ f)
    (onRight : [(w 2,false),(next,false),(w 3,true)] ∈ f) :
    ∃ g, ∃ t : Trace f g, [(next,false),(parent,true)] ∈ g ∧ t.cost ≤ 13 := by
  obtain ⟨g,t,core,ct⟩ := stripUnitPrefix [(w 1,true)]
    [(w 2,false),(w 3,false),(w 4,true)] links
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact noWrap)
  change t.cost ≤ 1 at ct
  obtain ⟨h,u,p,cu⟩ := orientedResolve (w 4) _ _
    [(w 2,false),(w 3,false)] [(parent,true)] [(w 2,false),(w 3,false),(parent,true)]
    core (t.keep _ parentSame) (by simp [or_comm,or_left_comm]) (by simp) (by simp)
  let already := t.thenDo u
  obtain ⟨i,v,j,cv⟩ := orientedResolve (w 3) _ _
    [(w 2,false),(next,false)] [(w 2,false),(parent,true)]
    [(w 2,false),(next,false),(parent,true)] (already.keep _ onRight) p
    (by simp [or_comm,or_left_comm]) (by simp [or_comm,or_left_comm]) (by simp)
  let before := already.thenDo v
  obtain ⟨g,z,e,cz⟩ := orientedResolve (w 2) _ _
    [(next,false)] [(next,false),(parent,true)] [(next,false),(parent,true)]
    (before.keep _ onLeft) j (by simp) (by simp) (by simp)
  refine ⟨g,before.thenDo z,e,?_⟩
  simp only [before,already,Trace.costThen]
  omega

end HittingXor.ER
