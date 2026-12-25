import IU1851CompactSetReciprocalDistanceVector
import Mathlib.SetTheory.Cardinal.Basic

open Set Filter Function
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

def CompactCoverOf (P : Set Cantor) (𝒞 : Set (Set Cantor)) : Prop :=
  𝒞.Nonempty ∧ (∀ F∈𝒞, IsCompact F ∧ F⊆P) ∧ P⊆⋃ F∈𝒞,F

def omegaWitnessCardinals {N : Type u} (I : PrintedIdeal N) : Set Cardinal.{u} :=
  (fun J : Set (N→ℕ) => Cardinal.mk ↑J) '' {J | OmegaWitnessFamily I J}

def compactCoverCardinals (P : Set Cantor) : Set Cardinal.{u} :=
  (fun 𝒞 : Set (Set Cantor) => Cardinal.lift.{u} (Cardinal.mk ↑𝒞)) ''
    {𝒞 | CompactCoverOf P 𝒞}

noncomputable def omegaWitnessNumber {N : Type u} (I : PrintedIdeal N) : Cardinal.{u} :=
  sInf (omegaWitnessCardinals I)

noncomputable def compactCoverNumber (P : Set Cantor) : Cardinal.{u} :=
  sInf (compactCoverCardinals.{u} P)

theorem some_compact_cover (P : Set Cantor) : ∃ 𝒞, CompactCoverOf P 𝒞 := by
  let 𝒞 : Set (Set Cantor) := insert ∅ ((fun p : Cantor => ({p} : Set Cantor)) '' P)
  refine ⟨𝒞,⟨∅,mem_insert _ _⟩,?_,?_⟩
  · intro F hF
    rcases hF with e | ⟨p,hp,rfl⟩
    · subst F
      exact ⟨isCompact_empty,empty_subset _⟩
    · exact ⟨isCompact_singleton,singleton_subset_iff.2 hp⟩
  · intro p hp
    exact mem_iUnion.2 ⟨{p},mem_iUnion.2 ⟨Or.inr ⟨p,hp,rfl⟩,mem_singleton p⟩⟩

theorem compact_cover_from_omega_witnesses {N : Type u} {I : PrintedIdeal N}
    (R : CantorRepresentation I) {J : Set (N→ℕ)} (hJ : OmegaWitnessFamily I J) :
    ∃ 𝒞 : Set (Set Cantor), CompactCoverOf R.P 𝒞 ∧
      Cardinal.lift.{u} (Cardinal.mk ↑𝒞) ≤ Cardinal.mk ↑J := by
  let v (j : N→ℕ) := vectorCluster R.e j univ
  let 𝒞 := v '' J
  obtain ⟨hNE,hAdm,hD⟩ := hJ
  refine ⟨𝒞,⟨hNE.image v,?_,?_⟩,?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨vectorCluster_isCompact R.e j univ,admissible_vectorCluster_subset_P R (hAdm j hj)⟩
  · intro p hp
    have hpK : p∈accumulation R.e univ := R.full ▸ (show p∈R.H∪R.P from Or.inr hp)
    obtain ⟨U,_,_,hUPrime⟩ := exists_infinite_subset_with_exact_accumulation hpK
      (accumulation_univ_avoids_discrete_range R.discrete hpK)
    have hU : U∉I.carrier := by
      intro h
      have hpU : p∈accumulation R.e U := hUPrime.symm ▸ mem_singleton p
      exact (Set.disjoint_left.1 R.disjoint (((R.ideal_iff U).1 h) hpU)) hp
    obtain ⟨j,hj,hUn⟩ := hD U hU
    obtain ⟨q,hq⟩ := vectorCluster_nonempty_of_unbounded (e:=R.e) hUn
    have hqU : q∈accumulation R.e U := vectorCluster_subset_accumulation R.injective R.discrete hq
    have hqp : q=p := mem_singleton_iff.1 (hUPrime ▸ hqU)
    subst q
    have hpv : p∈v j := mem_iInter.2 fun n =>
      closure_mono (image_mono (inter_subset_inter_left _ (Set.subset_univ U))) (mem_iInter.1 hq n)
    exact mem_iUnion.2 ⟨v j,mem_iUnion.2 ⟨⟨j,hj,rfl⟩,hpv⟩⟩
  · simpa only [𝒞,Cardinal.lift_uzero] using (Cardinal.mk_image_le_lift (f:=v) (s:=J))

theorem omega_witnesses_from_compact_cover {N : Type u} {I : PrintedIdeal N}
    (R : CantorRepresentation I) {𝒞 : Set (Set Cantor)} (hC : CompactCoverOf R.P 𝒞) :
    ∃ J : Set (N→ℕ), OmegaWitnessFamily I J ∧
      Cardinal.mk ↑J ≤ Cardinal.lift.{u} (Cardinal.mk ↑𝒞) := by
  classical
  have hVec (F : 𝒞) := compactSubsetP_has_exact_vector R (hC.2.1 F.val F.property).1
    (hC.2.1 F.val F.property).2
  choose j hj hr using hVec
  let J := range j
  have hJ : J.Nonempty := by
    obtain ⟨F,hF⟩ := hC.1
    exact ⟨j ⟨F,hF⟩,mem_range_self _⟩
  refine ⟨J,⟨hJ,?_,?_⟩,?_⟩
  · rintro _ ⟨F,rfl⟩
    exact hj F
  · intro U hU
    have hN : ¬ accumulation R.e U⊆R.H := fun h => hU ((R.ideal_iff U).2 h)
    obtain ⟨p,hp,hpH⟩ := not_subset.1 hN
    have hpK : p∈accumulation R.e univ := accumulation_mono (Set.subset_univ U) hp
    have hpHP : p∈R.H ∨ p∈R.P := show p∈R.H∪R.P from R.full.symm ▸ hpK
    obtain ⟨F,h⟩ := mem_iUnion.1 (hC.2.2 (hpHP.resolve_left hpH))
    obtain ⟨hFC,hpF⟩ := mem_iUnion.1 h
    let s : 𝒞 := ⟨F,hFC⟩
    exact ⟨j s,mem_range_self s,(hr s U).2 ⟨p,hp,hpF⟩⟩
  · simpa only [J,Cardinal.lift_uzero] using (Cardinal.mk_range_le_lift (f:=j))

/-- The actual minimum for every printed representation. Both indexing
families are nonempty even when P is empty. Cardinals are lifted only
to compare their universes; the underlying compact sets are the same. -/
theorem printed_1851_omegaWitnessNumber_eq_compactCoverNumber
    {N : Type u} {I : PrintedIdeal N} (R : CantorRepresentation I) :
    omegaWitnessNumber I = compactCoverNumber.{u} R.P := by
  obtain ⟨𝒞,h𝒞⟩ := some_compact_cover R.P
  obtain ⟨J,hJ,_⟩ := omega_witnesses_from_compact_cover R h𝒞
  have neC : (compactCoverCardinals.{u} R.P).Nonempty := ⟨_,⟨𝒞,h𝒞,rfl⟩⟩
  have neJ : (omegaWitnessCardinals I).Nonempty := ⟨_,⟨J,hJ,rfl⟩⟩
  apply le_antisymm
  · obtain ⟨𝒞',h𝒞',e⟩ := csInf_mem neC
    obtain ⟨J',hJ',hle⟩ := omega_witnesses_from_compact_cover R h𝒞'
    exact (csInf_le' (show Cardinal.mk ↑J'∈omegaWitnessCardinals I from ⟨J',hJ',rfl⟩)).trans
      (hle.trans_eq e)
  · obtain ⟨J',hJ',e⟩ := csInf_mem neJ
    obtain ⟨𝒞',h𝒞',hle⟩ := compact_cover_from_omega_witnesses R hJ'
    exact (csInf_le' (show Cardinal.lift.{u} (Cardinal.mk ↑𝒞')∈compactCoverCardinals.{u} R.P
      from ⟨𝒞',h𝒞',rfl⟩)).trans (hle.trans_eq e)

/-- Both infima above are genuine attained least cardinalities, even
for the improper ideal and the empty opposite part. -/
theorem exact_least_cardinalities_of_cantorRepresentation
    {N : Type u} {I : PrintedIdeal N} (R : CantorRepresentation I) :
    IsLeast (omegaWitnessCardinals I) (omegaWitnessNumber I) ∧
      IsLeast (compactCoverCardinals.{u} R.P) (compactCoverNumber.{u} R.P) := by
  obtain ⟨𝒞,h𝒞⟩ := some_compact_cover R.P
  obtain ⟨J,hJ,_⟩ := omega_witnesses_from_compact_cover R h𝒞
  have neC : (compactCoverCardinals.{u} R.P).Nonempty := ⟨_,⟨𝒞,h𝒞,rfl⟩⟩
  have neJ : (omegaWitnessCardinals I).Nonempty := ⟨_,⟨J,hJ,rfl⟩⟩
  exact ⟨⟨csInf_mem neJ,fun _ h => csInf_le' h⟩,
    ⟨csInf_mem neC,fun _ h => csInf_le' h⟩⟩

theorem compactCoverNumber_empty : compactCoverNumber.{u} (∅ : Set Cantor) = 1 := by
  have h : CompactCoverOf (∅ : Set Cantor) ({∅} : Set (Set Cantor)) := by
    refine ⟨⟨∅,mem_singleton _⟩,?_,empty_subset _⟩
    intro F hF
    have hEq : F = (∅ : Set Cantor) := mem_singleton_iff.1 hF
    rw [hEq]
    exact ⟨isCompact_empty,subset_rfl⟩
  have nE : (compactCoverCardinals.{u} (∅ : Set Cantor)).Nonempty := ⟨_,⟨_,h,rfl⟩⟩
  apply le_antisymm
  · have hM : Cardinal.lift.{u} (Cardinal.mk ↑({∅} : Set (Set Cantor)))∈
        compactCoverCardinals.{u} (∅ : Set Cantor) := ⟨_,h,rfl⟩
    simpa only [compactCoverNumber,Cardinal.mk_singleton,Cardinal.lift_one] using (csInf_le' hM)
  · obtain ⟨𝒞,h𝒞,e⟩ := csInf_mem nE
    let _ : Nonempty 𝒞 := h𝒞.1.to_subtype
    have hCard : 1 ≤ Cardinal.mk ↑𝒞 := Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero _)
    exact ((by simpa only [Cardinal.lift_one] using (Cardinal.lift_le.2 hCard) :
      1 ≤ Cardinal.lift.{u} (Cardinal.mk ↑𝒞))).trans_eq e

#print axioms printed_1851_omegaWitnessNumber_eq_compactCoverNumber
#print axioms compactCoverNumber_empty

end InvariantsUniversality.Return.CountableSeparation
