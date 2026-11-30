import HittingXor.MultiWitness

namespace HittingXor.ER

/-- The concrete conjunction and its row paths, indexed by source equation
    order. The interval bounds newly introduced parity gates. -/
structure RowMask (f : Cnf) (lo hi : Nat) (ws : List Nat) (rs : Affine.System)
    (truth zeroId hit : Nat) : Prop where
  lines : ∃ ids : Fin rs.length → Nat,
    (∀ i, ids i < hi) ∧
    (∀ i, ParityLaneScan f lo hi (rowSeed truth zeroId rs[i.val])
      (rowCoordinates ws rs[i.val]) (ids i)) ∧
    RowAndDefined f truth (List.ofFn ids) hit ∧
    (∀ i, [(hit,false),(ids i,false)] ∈ f)

theorem RowMask.transport (r : RowMask f lo hi ws rs truth zero hit)
    (keep : ∀ c ∈ f, c ∈ g) (low : lo' ≤ lo) (high : hi ≤ hi') :
    RowMask g lo' hi' ws rs truth zero hit := by
  obtain ⟨ids,range,scans,defn,proj⟩ := r.lines
  exact ⟨⟨ids,fun i => Nat.lt_of_lt_of_le (range i) high,
    fun i => (scans i).transport keep low high,defn.mono keep,fun i => keep _ (proj i)⟩⟩

end HittingXor.ER
