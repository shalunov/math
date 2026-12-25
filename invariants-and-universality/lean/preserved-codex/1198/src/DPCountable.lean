import DPCount
import DPVertical
import PrintedCompactBanachMaharamMonotonicity

/-! §11.9.8, lines 32–44. Bound the number of countable-type laws using
their joining operators, then lift the vertical Lebesgue laws to the square.
All multiplicities and homogeneous types are the public absolute Radon ones. -/

open MeasureTheory Set Function Cardinal
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
open scoped unitInterval

namespace DP45

/-- In both multiplicity calculations the exhibited singular family reaches
an uncountable bound on the entire class, so normalization fixes its size. -/
theorem multiplicity_eq_of_bounds {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {κ c : Cardinal.{0}} (hc : ℵ₀ < c)
    (hub : #(absoluteHomogeneousRadonClass X κ) ≤ c)
    {S : Set (Measure X)} (hS : S ∈ absoluteSingularRadonBanks X κ) (hcard : #S = c) :
    absoluteRadonMaharamMultiplicity X κ = c := by
  unfold absoluteRadonMaharamMultiplicity
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨S, hS, ?_⟩
    simp [normalizedMaharamMultiplicity, hcard, hc.not_ge, (aleph0_pos.trans hc).ne']
  · rintro _ ⟨T, hT, rfl⟩
    have hTle : #T ≤ c := (mk_le_mk_of_subset hT.1).trans hub
    change normalizedMaharamMultiplicity #T ≤ c
    unfold normalizedMaharamMultiplicity
    split
    · exact zero_le
    split
    · exact one_le_aleph0.trans hc.le
    · exact hTle

/-- Countably many generators suffice on every positive restriction of a
vertical law, and no finite family can generate such a restriction. -/
theorem verticalLebesgue_homogeneous (t : I) :
    AbsoluteHomogeneousLaw (verticalLebesgue t) ℵ₀ := by
  have := (verticalLebesgue_radon t).1
  refine ⟨by simp, ?_⟩
  intro D hD hpos
  obtain ⟨⟨S, hc, hgen⟩, hInf⟩ := verticalLebesgue_generators t D hD hpos
  have hmin := absoluteMeasuredType_min ((verticalLebesgue t).restrict D)
  apply le_antisymm
  · exact (hmin.2 ⟨S, hgen, rfl⟩).trans (le_aleph0_iff_set_countable.mpr hc)
  · obtain ⟨T, ht, he⟩ := hmin.1
    exact (aleph0_le_mk_set.mpr (hInf T ht)).trans_eq he

variable {H : Type} [TopologicalSpace H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (H × H)] [BorelSpace (H × H)]

omit [CompactSpace H] in
theorem countable_homogeneous_square_le
    (hX : #{μ : Measure H // IsProbabilityMeasure μ ∧ μ.Regular} ≤ 𝔠) :
    #(absoluteHomogeneousRadonClass (H × H) ℵ₀) ≤ 𝔠 := by
  refine le_trans ?_ (countableSquare_le_continuum hX)
  apply mk_subtype_le_of_subset
  intro θ hθ
  have hp : IsProbabilityMeasure θ := hθ.1
  refine ⟨hp, hθ.2.1, ?_⟩
  have htype := hθ.2.2.2 univ MeasurableSet.univ hθ.2.2.1
  rw [Measure.restrict_univ] at htype
  obtain ⟨S, hgen, hcard⟩ := (absoluteMeasuredType_min θ).1
  exact secondCountableLp_of_countable_mod_null θ S
    (le_aleph0_iff_set_countable.mp (hcard.trans htype).le) hgen

omit [MeasurableSpace H] [BorelSpace H] in
/-- A single extreme lift retains the exact homogeneous type via event trace. -/
theorem verticalLebesgue_lift (p : C(H × H, I × I)) (hp : Surjective p) (t : I) :
    ∃ ν ∈ absoluteHomogeneousRadonClass (H × H) ℵ₀, ν.map p = verticalLebesgue t := by
  have hprob := (verticalLebesgue_radon t).1
  have hreg := (verticalLebesgue_radon t).2
  obtain ⟨ν, hfin, hνR, hmap, hext, _⟩ :=
    compactRadon_extreme_lift_retains_measureAlgebra p hp (verticalLebesgue t)
  have hpν : IsProbabilityMeasure ν := by
    apply (Measure.isProbabilityMeasure_map_iff p.continuous.measurable.aemeasurable).mp
    rwa [hmap]
  have htr : EventTrace p ν := by
    refine (midpointExtremeLift_iff_eventTrace p p.continuous.measurable
      {η | η.map p = verticalLebesgue t} ν ?_ ?_).mp hext
    · intro η hη
      exact (show η.map p = verticalLebesgue t from hη).trans hmap.symm
    · intro η _ he
      exact he.trans hmap
  refine ⟨ν, ⟨hpν, hνR, ?_⟩, hmap⟩
  apply (absoluteHomogeneousLaw_map_iff_of_eventTrace p.continuous.measurable ν htr).mp
  rw [hmap]
  exact verticalLebesgue_homogeneous t

/-- §11.9.8, second paragraph. Distinct lifts are separated by preimages
of disjoint full-measure Borel sets in the unit square. -/
theorem countable_multiplicity
    (hX : #{μ : Measure H // IsProbabilityMeasure μ ∧ μ.Regular} ≤ 𝔠)
    (f : C(H, unitInterval)) (hf : Function.Surjective f) :
    absoluteRadonMaharamMultiplicity (H × H) ℵ₀ = 𝔠 := by
  let p : C(H × H, I × I) := ⟨fun z => (f z.1, f z.2),
    (f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)⟩
  have hp : Surjective p := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    exact ⟨(x, y), rfl⟩
  choose ν hν hmap using verticalLebesgue_lift p hp
  have hsep : Pairwise (fun s t => ν s ⟂ₘ ν t) := by
    intro s t hst
    have h : (ν s).map p ⟂ₘ (ν t).map p := by
      rw [hmap, hmap]
      exact verticalLebesgue_singular hst
    obtain ⟨V, hV, hVs, hVt⟩ := h
    rw [Measure.map_apply p.continuous.measurable hV] at hVs
    rw [Measure.map_apply p.continuous.measurable hV.compl, preimage_compl] at hVt
    exact ⟨p ⁻¹' V, p.continuous.measurable hV, hVs, hVt⟩
  have hinj : Injective ν := by
    intro s t he
    by_contra hst
    have h : ν s ⟂ₘ ν t := hsep hst
    rw [he, Measure.MutuallySingular.self_iff] at h
    have := (hν t).1
    exact IsProbabilityMeasure.ne_zero _ h
  apply multiplicity_eq_of_bounds aleph0_lt_continuum
    (countable_homogeneous_square_le hX) (S := range ν)
  · constructor
    · rintro _ ⟨t, rfl⟩
      exact hν t
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
      exact hsep (fun h => hne (congrArg ν h))
  · rw [mk_range_eq ν hinj, mk_unitInterval]

#print axioms multiplicity_eq_of_bounds
#print axioms verticalLebesgue_homogeneous
#print axioms countable_homogeneous_square_le
#print axioms verticalLebesgue_lift
#print axioms countable_multiplicity

end DP45
