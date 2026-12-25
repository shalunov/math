import IU1852Dominating
import IU1852ClosedCopy

open Set Function Topology
open scoped Cardinal Topology

namespace InvariantsUniversality.Return.CountableSeparation

universe u

/-- Moving compact subsets of P into the subtype and taking preimages
under the relatively closed copy gives a cover of the whole Baire space. -/
theorem pullback_compact_cover_along_copy {P : Set Cantor}
    {f : BaireCode → P} (hf : IsClosedEmbedding f)
    {C : Set (Set Cantor)} (hC : CompactCoverOf P C) :
    ∃ B, BaireCompactCover B ∧ Cardinal.mk ↑B ≤ Cardinal.mk ↑C := by
  let v : P → Cantor := Subtype.val
  let pull (F : Set Cantor) := f ⁻¹' (v ⁻¹' F)
  refine ⟨pull '' C,⟨hC.1.image pull,?_,?_⟩,Cardinal.mk_image_le⟩
  · rintro _ ⟨F,hF,rfl⟩
    obtain ⟨hc,hs⟩ := hC.2.1 F hF
    have hv : F ⊆ range v := fun p hp => ⟨⟨p,hs hp⟩,rfl⟩
    have hi : IsInducing v := IsEmbedding.subtypeVal.isInducing
    exact hf.isCompact_preimage (hi.isCompact_preimage' hc hv)
  · intro x
    obtain ⟨F,hF⟩ := mem_iUnion.1 (hC.2.2 (f x).property)
    obtain ⟨hFC,hx⟩ := mem_iUnion.1 hF
    exact ⟨pull F,mem_image_of_mem pull hFC,hx⟩

/-- Conversely the very surjection used to construct the tree sends
a compact cover of Baire space to one of P without increasing its size. -/
theorem pushforward_compact_cover_along_surjection {P : Set Cantor}
    {Φ : BaireCode → Cantor} (hc : Continuous Φ) (hr : range Φ = P)
    {B : Set (Set BaireCode)} (hB : BaireCompactCover B) :
    ∃ C, CompactCoverOf P C ∧ Cardinal.mk ↑C ≤ Cardinal.mk ↑B := by
  let push (F : Set BaireCode) := Φ '' F
  refine ⟨push '' B,⟨hB.1.image push,?_,?_⟩,Cardinal.mk_image_le⟩
  · rintro _ ⟨F,hF,rfl⟩
    refine ⟨(hB.2.1 F hF).image hc,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact hr.subset (mem_range_self x)
  · intro p hp
    obtain ⟨x,rfl⟩ := hr.symm.subset hp
    obtain ⟨F,hF,hx⟩ := hB.2.2 x
    exact mem_iUnion.2 ⟨push F,mem_iUnion.2 ⟨mem_image_of_mem push hF,mem_image_of_mem Φ hx⟩⟩

/-- The lower bound uses relative closedness inside P. It does not
require P itself to be closed in the ambient Cantor space. -/
theorem dominatingNumber_le_compactCoverNumber {P : Set Cantor}
    {f : BaireCode → P} (hf : IsClosedEmbedding f) :
    Cardinal.lift.{u} dominatingNumber ≤ compactCoverNumber.{u} P := by
  obtain ⟨C,hC⟩ := some_compact_cover P
  have hne : (compactCoverCardinals.{u} P).Nonempty := ⟨_,C,hC,rfl⟩
  obtain ⟨C',hC',he⟩ := csInf_mem hne
  obtain ⟨B,hB,hcard⟩ := pullback_compact_cover_along_copy hf hC'
  exact (Cardinal.lift_le.2 ((dominatingNumber_le_cover hB).trans hcard)).trans_eq he

theorem compactCoverNumber_le_dominatingNumber {P : Set Cantor}
    {Φ : BaireCode → Cantor} (hc : Continuous Φ) (hr : range Φ = P) :
    compactCoverNumber.{u} P ≤ Cardinal.lift.{u} dominatingNumber := by
  obtain ⟨B,hB,hle⟩ := exists_baire_compact_cover
  obtain ⟨C,hC,hcard⟩ := pushforward_compact_cover_along_surjection hc hr hB
  have hm : Cardinal.lift.{u} (Cardinal.mk ↑C) ∈ compactCoverCardinals.{u} P :=
    ⟨C,hC,rfl⟩
  exact (csInf_le' hm).trans (Cardinal.lift_le.2 (hcard.trans hle))

#print axioms pullback_compact_cover_along_copy
#print axioms pushforward_compact_cover_along_surjection
#print axioms dominatingNumber_le_compactCoverNumber
#print axioms compactCoverNumber_le_dominatingNumber

end InvariantsUniversality.Return.CountableSeparation
