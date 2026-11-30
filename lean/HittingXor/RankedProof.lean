import HittingXor.ActiveCoordinates
import HittingXor.CertificateProof

namespace HittingXor.ER

/-- The compact proof uses names charged to actual input occurrences. The
    same construction gives an ER refutation over the original clause names;
    extensions use disjoint IDs after the original arena. -/
theorem emitRankedAffineCompactBits (cert : Affine.Certificate n original)
    (bounded : Bounded n original) (M : Nat) (widthBound : ∀ c ∈ original, c.length ≤ M) :
    let ids := Affine.activeIds n (Affine.namedLive original cert.flats)
    let source := original.map (fun c => c.map (Affine.rankLit ids))
    let ranked := Affine.rankNamedCertificate cert
    let k := ranked.flats.length
    let cap := rectangleCap ranked.flats
    ids.length ≤ (Affine.namedOccurrences original cert.flats).length ∧
    ∃ b q, b ≤ k*M ∧ q ≤ k*k+b ∧
      let space := ids.length+exclusionArena ids.length k cap b q+
        certificateMainArena ranked.flats ids.length
      let steps := exclusionBudget ids.length k cap b q M+
        certificateMainCost ranked.flats ids.length+k
      ∃ arena out, ∃ p : CompactEmission arena (source.map (compact arena)) out,
        [] ∈ out ∧ arena ≤ space ∧
        p.bits.length ≤ (3*steps)*recordLimit space (original.length+3*steps) := by
  dsimp only
  refine ⟨Affine.namedWidth,?_⟩
  have b := Affine.rankedNamedBounded cert bounded
  have width : ∀ c ∈ original.map
      (fun c => c.map (Affine.rankLit (Affine.activeIds n (Affine.namedLive original cert.flats)))),
      c.length ≤ M := by
    intro c hc
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hc
    simpa using widthBound row hm
  simpa only [List.length_map] using
    emitAffineCompactBits (Affine.rankNamedCertificate cert) b M width

theorem emitOriginalNames (cert : Affine.Certificate n original)
    (bounded : Bounded n original) (M : Nat) (widthBound : ∀ c ∈ original, c.length ≤ M) :
    Nonempty (Refutation original) := by
  let ids := Affine.activeIds n (Affine.namedLive original cert.flats)
  let source := original.map (fun c => c.map (Affine.rankLit ids))
  have b : Bounded ids.length source := Affine.rankedNamedBounded cert bounded
  have width : ∀ c ∈ source, c.length ≤ M := by
    intro c hc
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hc
    simpa using widthBound row hm
  obtain ⟨_,_,_,_,_,_,_,e,_,empty,_,_,_,_⟩ :=
    emitAffineRefutation (Affine.rankNamedCertificate cert) b M width
  have uniq : ids.Nodup := (List.filter_sublist _).nodup (List.nodup_range n)
  have below : ∀ i ∈ ids, i < n := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have inject : ∀ {i j}, Affine.expandName n ids i = Affine.expandName n ids j → i = j :=
    Affine.expandInjective uniq below
  have inverse : renameCnf (Affine.expandName n ids) source = original := Affine.expandRankedCnf bounded
  exact ⟨inverse ▸ (e.close (.done empty)).rename inject⟩

end HittingXor.ER
