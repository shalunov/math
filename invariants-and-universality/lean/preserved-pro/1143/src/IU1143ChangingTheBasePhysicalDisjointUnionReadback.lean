module

public import IU1143ChangingTheBasePhysicalRebasedInsertionTV

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

noncomputable section
variable {I : Type*} {V : I → Type*}

private theorem sumBandMk_preimage_image_other {i j : I} (hne : j ≠ i) (C : Set (V i)) :
    (Sigma.mk j : V j → Σ i,V i) ⁻¹' (Sigma.mk i '' C) = ∅ := by
  ext x
  constructor
  · rintro ⟨y,_,hy⟩
    exact False.elim (hne (congrArg Sigma.fst hy).symm)
  · simp

private theorem sumBandRanges_disjoint :
    Pairwise (Function.onFun Disjoint (fun i : I => range (Sigma.mk i : V i → Σ j,V j))) := by
  intro i j hne
  change Disjoint (range (Sigma.mk i : V i → Σ k,V k)) (range (Sigma.mk j : V j → Σ k,V k))
  rw [Set.disjoint_left]
  rintro x ⟨a,rfl⟩ ⟨b,hb⟩
  exact hne (congrArg Sigma.fst hb).symm

variable [∀ i,MeasurableSpace (V i)]

set_option maxHeartbeats 600000 in
/-- Recover all individual pieces from the actual measurable
disjoint-union carrier. Countable support comes from generated-band
membership; no countability or sigma-finiteness of the bank is needed. -/
theorem sumBandLaw_surjective_on_generated (r : ∀ i,Measure (V i))
    (w : Measure (Σ i,V i)) [IsFiniteMeasure w]
    (hw : CountablyGeneratedAC (sumBandReferences r) w) :
    ∃ u : CoordinatePositiveL1 r, sumBandLaw r u = w := by
  classical
  obtain ⟨K,hK,hAC⟩ := hw
  let : Countable K := hK.to_subtype
  let R (i : I) := range (Sigma.mk i : V i → Σ j,V j)
  let C := ⋃ i : K, R i.1
  have hR (i : I) : MeasurableSet (R i) := (measurableEmbedding_sumBandMk i).measurableSet_range
  have hC : MeasurableSet C := MeasurableSet.iUnion fun i => hR i.1
  have outside_map_zero (i : K) {D : Set (Σ i,V i)} (hD : MeasurableSet D)
      (hDsub : D ⊆ Cᶜ) : sumBandReferences r i.1 D = 0 := by
    rw [sumBandReferences,Measure.map_apply (measurable_sumBandMk _) hD]
    have he : (Sigma.mk i.1 : V i.1 → Σ j,V j) ⁻¹' D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hDsub hx) (mem_iUnion.mpr ⟨i,mem_range_self x⟩)
    rw [he,measure_empty]
  have hOutside {D : Set (Σ i,V i)} (hD : MeasurableSet D) (hDsub : D ⊆ Cᶜ) : w D = 0 := by
    apply hAC
    rw [Measure.sum_apply _ hD]
    simp only [outside_map_zero _ hD hDsub,tsum_zero]
  have hFull : w.restrict C = w := by
    have hs := Measure.restrict_add_restrict_compl (μ := w) hC
    rw [Measure.restrict_eq_zero.mpr (hOutside hC.compl Subset.rfl),add_zero] at hs
    exact hs
  let u (i : I) := w.comap (Sigma.mk i : V i → Σ j,V j)
  have hCut (i : I) : (u i).map (Sigma.mk i) = w.restrict (R i) :=
    (measurableEmbedding_sumBandMk i).map_comap w
  have hACj (i : I) : u i ≪ r i := by
    apply Measure.AbsolutelyContinuous.mk
    intro E hE hn
    let D := (Sigma.mk i : V i → Σ j,V j) '' E
    have hD : MeasurableSet D := (measurableEmbedding_sumBandMk i).measurableSet_image' hE
    rw [show u i E = w D from (measurableEmbedding_sumBandMk i).comap_apply w E]
    apply hAC
    rw [Measure.sum_apply _ hD]
    have hnone (k : K) : sumBandReferences r k.1 D = 0 := by
      rw [sumBandReferences,Measure.map_apply (measurable_sumBandMk _) hD]
      by_cases hk : k.1 = i
      · subst i
        rwa [show (Sigma.mk k.1 : V k.1 → Σ j,V j) ⁻¹' D = E from
          sigma_mk_injective.preimage_image _]
      · rw [show (Sigma.mk k.1 : V k.1 → Σ j,V j) ⁻¹' D = ∅ from
          sumBandMk_preimage_image_other hk E,measure_empty]
    simp only [hnone,tsum_zero]
  have hSum : Measure.sum (fun i => (u i).map (Sigma.mk i)) = w := by
    ext E hE
    have hSupp : Function.support (fun i : I => (w.restrict (R i)) E) ⊆ K := by
      intro i hi
      by_contra hn
      have hsub : R i ⊆ Cᶜ := by
        intro x hx hxc
        obtain ⟨k,hxk⟩ := mem_iUnion.mp hxc
        exact Set.disjoint_left.mp (sumBandRanges_disjoint (V := V) (show i ≠ k.1 from
          fun eq => hn (eq.symm ▸ k.2))) hx hxk
      have hz := hOutside ((hR i)) hsub
      exact hi (congrArg (fun v : Measure (Σ i,V i) => v E) (Measure.restrict_eq_zero.mpr hz))
    rw [Measure.sum_apply _ hE]
    simp_rw [hCut]
    rw [← tsum_subtype_eq_of_support_subset hSupp]
    have hDis : Pairwise (Function.onFun Disjoint (fun k : K => R k.1)) :=
      fun i j hij => sumBandRanges_disjoint (V := V) (fun eq => hij (Subtype.ext eq))
    rw [← Measure.restrict_iUnion_apply hDis (fun k => hR k.1) hE]
    exact congrArg (fun a : Measure (Σ i,V i) => a E) hFull
  have hFinite : (∑' i,u i univ) ≠ ∞ := by
    have he := congrArg (fun a : Measure (Σ i,V i) => a univ) hSum
    rw [Measure.sum_apply _ MeasurableSet.univ] at he
    simp_rw [Measure.map_apply (measurable_sumBandMk _) MeasurableSet.univ,preimage_univ] at he
    rw [he]
    exact measure_ne_top w univ
  exact ⟨⟨u,hACj,hFinite⟩,hSum⟩

/-- Slot readback reverses insertion on the whole coordinate bank
even when its index type is uncountable. -/
theorem sumBandLaw_readback (r : ∀ i,Measure (V i)) (u : CoordinatePositiveL1 r) (i : I) :
    (sumBandLaw r u).comap (Sigma.mk i : V i → Σ j,V j) = u.1 i := by
  classical
  ext C hC
  let D := (Sigma.mk i : V i → Σ j,V j) '' C
  have hD : MeasurableSet D := (measurableEmbedding_sumBandMk i).measurableSet_image' hC
  rw [(measurableEmbedding_sumBandMk i).comap_apply _ C,
    sumBandLaw,Measure.sum_apply _ hD,tsum_eq_single i]
  · rw [Measure.map_apply (measurable_sumBandMk _) hD]
    exact congrArg (u.1 i) (sigma_mk_injective.preimage_image _)
  · intro j hn
    rw [Measure.map_apply (measurable_sumBandMk _) hD]
    rw [show (Sigma.mk j : V j → Σ k,V k) ⁻¹' D = ∅ from
      sumBandMk_preimage_image_other hn C,measure_empty]

def sumBandLawEquiv (r : ∀ i,Measure (V i)) :
    CoordinatePositiveL1 r ≃ SourcePositiveL1 (sumBandReferences r) :=
  Equiv.ofBijective
    (fun u => ⟨sumBandLaw r u,inferInstance,sumBandLaw_mem r u⟩) <| by
      constructor
      · intro u v h
        have hv : sumBandLaw r u = sumBandLaw r v := congrArg Subtype.val h
        apply Subtype.ext
        funext i
        rw [← sumBandLaw_readback r u i,← sumBandLaw_readback r v i,hv]
      · intro u
        let : IsFiniteMeasure u.1 := u.2.1
        obtain ⟨v,hv⟩ := sumBandLaw_surjective_on_generated r u.1 u.2.2
        exact ⟨v,Subtype.ext hv⟩

#print axioms sumBandLawEquiv
#print axioms sumBandLaw_surjective_on_generated
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
