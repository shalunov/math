module

public import IU1021OriginalSignedBandToPublicQuotientSchedule
public import QuotaFeas

@[expose] public section
open MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.SeparateAccuracies

noncomputable section

variable {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The finite-panel mixing witness is the actual mixture of the two
input probability laws, in the same original signed band and fixed
marginal. Its scores are affine on every original measurable event. -/
theorem originalSignedFixedMarginal_realEventMix_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (μ : Measure Z) [IsProbabilityMeasure μ]
    (u v : {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ})
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ w : {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ},
      ∀ C : Set (Z × Y), (w.val : Measure (Z × Y)).real C =
        a * (u.val : Measure (Z × Y)).real C + b * (v.val : Measure (Z × Y)).real C := by
  let p : Measure (Z × Y) := u.val
  let q : Measure (Z × Y) := v.val
  let a' : ℝ≥0 := ⟨a,ha⟩
  let b' : ℝ≥0 := ⟨b,hb⟩
  let w := a' • p + b' • q
  have hpf : p.fst = μ := u.property.1
  have hqf : q.fst = μ := v.property.1
  obtain ⟨_, hpH⟩ := u.property.2
  obtain ⟨_, hqH⟩ := v.property.2
  have hsum : a' + b' = 1 := Subtype.ext hab
  have hwf : w.fst = μ := by
    change (a' • p + b' • q).map Prod.fst = μ
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul a' measurable_fst.aemeasurable,
      Measure.map_smul b' measurable_fst.aemeasurable]
    change a' • p.fst + b' • q.fst = μ
    rw [hpf, hqf, ← add_smul, hsum, one_smul]
  have hwMass : w univ = 1 := by rw [← Measure.fst_univ, hwf, measure_univ]
  let hProb : IsProbabilityMeasure w := ⟨hwMass⟩
  let _ : IsProbabilityMeasure w := hProb
  have hwH : w.toSignedMeasure ∈ H := by
    change (a' • p + b' • q).toSignedMeasure ∈ H
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul,
      NNReal.smul_def, NNReal.smul_def]
    exact H.add_mem (H.smul_mem a hpH) (H.smul_mem b hqH)
  have hwFin : IsFiniteMeasure w := inferInstance
  refine ⟨⟨⟨w,hProb⟩,hwf,⟨hwFin,hwH⟩⟩, ?_⟩
  intro C
  change (a' • p + b' • q).real C = a * p.real C + b * q.real C
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  rfl

/-- Original finite quota test over the exact compact fixed-law body.
The rational vector is a literal Fin n → ℚ in the probability simplex,
not a real-price approximation or a padded class. -/
theorem originalSignedFixedMarginal_panel_quota_iff_rational_score_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hComp : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ})
    (hNonempty : {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ}.Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (α : ℝ≥0∞) (hα : α ≠ ∞) :
    (∃ q ∈ originalSignedFixedMarginalFamily1021 H μ, ∀ i, α ≤ q (L i : Set (Z × Y))) ↔
      ∀ r : Fin n → ℚ, (∀ i, 0 ≤ r i) → (∑ i, r i) = 1 →
        α.toReal ≤ quotaSupport (fun q : {q : ProbabilityMeasure (Z × Y) |
          (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ} =>
          ∑ i, (r i : ℝ) * (q.val : Measure (Z × Y)).real (L i : Set (Z × Y))) := by
  classical
  let F := {q : ProbabilityMeasure (Z × Y) |
    (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ}
  let _ : CompactSpace F := isCompact_iff_compactSpace.1 hComp
  let _ : Nonempty F := hNonempty.to_subtype
  let g (i : Fin n) (q : F) := (q.val : Measure (Z × Y)).real (L i : Set (Z × Y))
  have husc (i : Fin n) : UpperSemicontinuous (g i) :=
    (closed_mass_usc (L i : Set (Z × Y)) (L i).isCompact.isClosed).comp continuous_subtype_val
  have hMix : JointQuotaMix g := by
    intro u v a b ha hb hab
    obtain ⟨w,hw⟩ := originalSignedFixedMarginal_realEventMix_1021 H μ u v a b ha hb hab
    exact ⟨w,fun i => (hw (L i : Set (Z × Y))).ge⟩
  have hCover :
      (∃ q ∈ originalSignedFixedMarginalFamily1021 H μ, ∀ i, α ≤ q (L i : Set (Z × Y))) ↔
        ∃ q : F, ∀ i, α.toReal ≤ g i q := by
    constructor
    · rintro ⟨q,hq,hHit⟩
      have hp : IsProbabilityMeasure q := ⟨by rw [← Measure.fst_univ, hq.1, measure_univ]⟩
      refine ⟨⟨⟨q,hp⟩,hq⟩,fun i => ENNReal.toReal_mono ?_ (hHit i)⟩
      let _ : IsProbabilityMeasure q := hp
      exact measure_ne_top q _
    · rintro ⟨q,hHit⟩
      refine ⟨q.val,q.property,fun i => (ENNReal.toReal_le_toReal hα ?_).mp (hHit i)⟩
      exact measure_ne_top (q.val : Measure (Z × Y)) _
  rw [hCover, compact_quotas_iff_rational_support_tests g (fun _ => α.toReal) husc hMix]
  have hMass (r : Fin n →₀ ℚ) : quotaMass r = ∑ i, r i := by
    unfold quotaMass
    rw [Finsupp.sum_fintype _ _ (by simp)]
  have hWeight (r : Fin n →₀ ℚ) (a : Fin n → ℝ) :
      quotaWeight r a = ∑ i, (r i : ℝ) * a i := by
    unfold quotaWeight
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Rat.smul_def]
  have hConst (r : Fin n →₀ ℚ) (hr : quotaMass r = 1) :
      quotaWeight r (fun _ => α.toReal) = α.toReal := by
    rw [hWeight, ← Finset.sum_mul]
    have hr' : ∑ i, (r i : ℝ) = 1 := by
      exact_mod_cast (hMass r).symm.trans hr
    rw [hr', one_mul]
  constructor
  · intro h r hr hr1
    let r' : Fin n →₀ ℚ := Finsupp.equivFunOnFinite.symm r
    have hr' : ∀ i, 0 ≤ r' i := by
      intro i
      simpa only [r', Finsupp.equivFunOnFinite_symm_apply_apply] using hr i
    have hr1' : quotaMass r' = 1 := by
      rw [hMass]
      simpa only [r', Finsupp.equivFunOnFinite_symm_apply_apply] using hr1
    have hh := h r' hr' hr1'
    simp only [hConst r' hr1', hWeight, r', Finsupp.equivFunOnFinite_symm_apply_apply, g] at hh
    exact hh
  · intro h r hr hr1
    have hh := h (⇑r) hr ((hMass r).symm.trans hr1)
    simpa only [hConst r hr1, hWeight, g] using hh

end

end InvariantsUniversality.InvariantChoice.Concentration1021
