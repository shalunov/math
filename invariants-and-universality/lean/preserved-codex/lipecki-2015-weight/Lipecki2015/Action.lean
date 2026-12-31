import Lipecki2015.Change
import Lipecki2015.Approx
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
set_option maxSynthPendingDepth 5
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

abbrev Dual (S : Type*) [TopologicalSpace S] [CompactSpace S] := C(S,ℝ) →L[ℝ] ℝ
def action (g : C(S,ℝ)) : Dual S →L[ℝ] Dual S :=
  (ContinuousLinearMap.mul ℝ C(S,ℝ) g).precomp ℝ

variable {μ ν : Measure X} {b : X → ℝ≥0∞} {p : C(S,X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option linter.unusedSectionVars false in
theorem Change.bound (h : Change μ ν b) {v w : Measure S} [IsFiniteMeasure v] [IsFiniteMeasure w]
    (m : v.map p = μ) (e : w = v.withDensity (b ∘ p)) (g : C(X,ℝ)) :
    ‖radonIntegralDual w - action (g.comp p) (radonIntegralDual v)‖ ≤
      ∫ x, ‖(b x).toReal - g x‖ ∂μ := by
  have hp := p.continuous.measurable
  have hv := h.lift hp m
  let f := fun x => (b x).toReal
  have fi : Integrable f μ := integrable_toReal_of_lintegral_ne_top h.measurable.aemeasurable h.int
  have gi := g.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ai : Integrable (fun x => ‖f x - g x‖) (v.map p) := m.symm ▸ (fi.sub gi).norm
  have eq : ∫ x, ‖f x - g x‖ ∂μ = ∫ y, ‖f (p y) - g (p y)‖ ∂v := by
    rw [← m,integral_map hp.aemeasurable ai.aestronglyMeasurable]
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro k
  change ‖(∫ y, k y ∂w) - ∫ y, g (p y) * k y ∂v‖ ≤ (∫ x, ‖f x - g x‖ ∂μ) * ‖k‖
  rw [e,integral_withDensity_eq_integral_toReal_smul hv.measurable
     (hv.finite.mono fun _ t => t.lt_top),eq,← integral_mul_const]
  have fk : Integrable (fun y => f (p y) * k y) v :=
    ((show Integrable f (v.map p) by rwa [m]).comp_measurable hp).mul_bdd
      k.continuous.aestronglyMeasurable (Eventually.of_forall k.norm_coe_le_norm)
  have gk : Integrable (fun y => g (p y) * k y) v :=
    ((show Integrable g (v.map p) by rwa [m]).comp_measurable hp).mul_bdd
      k.continuous.aestronglyMeasurable (Eventually.of_forall k.norm_coe_le_norm)
  change ‖(∫ y, f (p y) * k y ∂v) - ∫ y, g (p y) * k y ∂v‖ ≤ _
  rw [← integral_sub fk gk]
  apply norm_integral_le_of_norm_le ((ai.comp_measurable hp).mul_const _)
  exact Eventually.of_forall fun y => by
    change ‖f (p y) * k y - g (p y) * k y‖ ≤ ‖f (p y) - g (p y)‖ * ‖k‖
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm y) (norm_nonneg _)

variable [μ.Regular] [TopologicalSpace Y]
    {P Q : Y → Measure S} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]

theorem Change.continuous_action (h : Change μ ν b) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Dual S →L[ℝ] Z)
    (c : ∀ g : C(S,ℝ), Continuous fun i => L (action g (radonIntegralDual (P i)))) :
    Continuous fun i => L (radonIntegralDual (Q i)) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,a⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have bnd : 0 < ‖L‖ + 1 := by positivity
  obtain ⟨g,hg⟩ := base_approx
    (integrable_toReal_of_lintegral_ne_top h.measurable.aemeasurable h.int) (div_pos hε bnd)
  refine ⟨_,c (g.comp p),fun i => a ?_⟩
  change dist (L (radonIntegralDual (Q i))) (L (action (g.comp p) (radonIntegralDual (P i)))) < ε
  rw [dist_eq_norm,← map_sub]
  apply (L.le_opNorm _).trans_lt
  calc
    _ ≤ (‖L‖ + 1) * ‖radonIntegralDual (Q i) - action (g.comp p) (radonIntegralDual (P i))‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := (lt_div_iff₀' bnd).mp ((h.bound (m i) (e i) g).trans_lt hg)

end Lipecki2015
