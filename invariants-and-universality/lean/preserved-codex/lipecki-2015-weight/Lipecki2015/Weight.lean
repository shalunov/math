import Lipecki2015.Regular
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

variable {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)] [Nonempty Y]
  {p : S → X} {μ : Measure X} [IsFiniteMeasure μ] {L U : Set X} {N : X → ℕ}

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem zero_infinite [∀ i, (P i).Regular] (hp : Measurable p)
    (full : GeneratedCompleteLiftFamily P p μ)
    (hw : IsCompact (range fun i => radonBanachWeak (P i)))
    (M : DominationModel P p μ L U N) : μ U = 0 := by
  by_contra hn
  have h := ENNReal.toReal_pos hn (measure_ne_top μ U)
  obtain ⟨i,hi⟩ := radonBanachWeak_uniform_disjoint P hw M.diffuseCarrier
    M.diffuseMeasurable M.diffuseDisjoint _ h
  obtain ⟨y,hy,_⟩ := M.uniformLaw_hasExtension hp full i
  have mass : M.diffuseRow i (M.diffuseCarrier i) = μ U := by
    have e := congrArg (fun v : Measure X => v univ) (M.diffuseSpec i).1.2
    have pz : M.diffuseRow i (M.diffuseCarrier i)ᶜ = 0 := (M.diffuseSpec i).2
    simpa [Measure.map_apply hp MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
      ← measure_add_measure_compl (μ := M.diffuseRow i) (M.diffuseMeasurable i),pz] using e
  apply (not_le_of_gt (hi i le_rfl y))
  rw [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (by rw [hy,Measure.add_apply,mass]; exact le_add_self)

def reciprocal (N : X → ℕ) (x : X) : ℝ≥0∞ := (N x : ℝ≥0∞)⁻¹

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem reciprocal_measurable (h : Measurable N) : Measurable (reciprocal N) :=
  (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp h

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] [BorelSpace S] in
theorem source_mono {v w : Measure S} (h : v ≤ w) (b : S → ℝ≥0∞) :
    v.withDensity b ≤ w.withDensity b := by
  apply Measure.le_iff.mpr
  intro A a
  rw [withDensity_apply _ a,withDensity_apply _ a]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]
     [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] [∀ i, IsFiniteMeasure (P i)] [Nonempty Y] [IsFiniteMeasure μ] in
theorem weighted_upper (hp : Measurable p) (M : DominationModel P p μ L U N) :
    M.upperMeasure.withDensity (reciprocal N ∘ p) = M.uniformLaw := by
  rw [DominationModel.upperMeasure,withDensity_sum,DominationModel.uniformLaw]
  apply congrArg Measure.sum
  funext j
  apply withDensity_congr_ae
  have a : ∀ᵐ x ∂(M.simplex.row j).map p, x ∈ L ∩ {x | j < N x} := by
    rw [M.simplex.marginal]
    exact ae_restrict_mem (M.measurableL.inter (finiteRow_mask_measurable M.measurableN j))
  filter_upwards [ae_of_ae_map hp.aemeasurable a] with x hx
  exact (ite_eq_left (show j < N (p x) from hx.2)).symm

omit [TopologicalSpace S] [T2Space S] [CompactSpace S] [BorelSpace S]
     [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem reciprocal_bound (hp : Measurable p) (hP : ∀ i, (P i).map p = μ)
    (full : GeneratedCompleteLiftFamily P p μ)
    (M : DominationModel P p μ L U N) (hu : μ U = 0) :
    (∀ᵐ x ∂μ, 0 < N x) ∧ ∃ y, ∀ i, (P i).withDensity (reciprocal N ∘ p) ≤ P y := by
  have hl : μ.restrict L = μ := by
    have hz := M.complements.trans (Measure.restrict_eq_zero.mpr hu)
    simpa only [hz,add_zero] using Measure.restrict_add_restrict_compl (μ := μ) M.measurableL
  obtain ⟨a,ac⟩ := M.uniformLaw_spec hp
  let : IsFiniteMeasure M.uniformLaw := measure_solidHull_finite hp (a.trans hl).le
  obtain ⟨y,e⟩ := full M.uniformLaw ac (a.trans hl)
  refine ⟨hl ▸ M.positiveN,y,fun i => ?_⟩
  rw [e,← weighted_upper hp M]
  exact source_mono (M.upperMeasure_dominates hp hP hu i) _
end Lipecki2015
