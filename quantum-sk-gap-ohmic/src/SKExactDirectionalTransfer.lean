module
public import SKActualQuadraticResponse
public import SKOriginalSignedProbeInterval

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open SKPressureContact

variable {Γ β : ℝ} {D : Kern}

/-- The needed cap comparison is not stronger than the original
finite-volume secant gate. In the reverse direction, fix a positive
step first, pass the actual marked and unmarked pressures to infinite
volume, and only then remove the arbitrary secant tolerance. -/
theorem optimizer_probe_le_of_secant_upper (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : SecantUpper Γ hb D) {w : ℝ} (hw : 0 < w) {Y : Kern}
    (y : Y ∈ optimizerSet β (physicalF Γ β) 0) :
    oscProbe β Y w ≤ oscProbe β D w := by
  have f := physicalF_exact hg hb
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨u,hu,hs⟩ := h w hw ε he
  have a := (marked_pressure_limit hg hb f (u • probeMark hb w)).sub
    (marked_pressure_limit hg hb f 0)
  have b := le_of_tendsto a hs
  have c := contact_compare hg hb f (D:=Y) y (u • probeMark hb w)
  rw [zero_sub,inner_neg_right,real_inner_smul_right,probe_pair hb] at c
  apply le_of_mul_le_mul_left _ hu
  linarith

theorem actual_probe_cap_dominance_iff_secant_upper (hg : 0 ≤ Γ) (hb : 0 < β) :
    ActualProbeCapDominance Γ hb D ↔ SecantUpper Γ hb D := by
  refine ⟨fun h => cap_inequality hg hb (actual_cap_compare_of_one_per_probe hb h),?_⟩
  intro h w hw
  obtain ⟨Y,y⟩ := probe_cap_exists hg hb (physicalF_exact hg hb) w
  exact ⟨Y,y,optimizer_probe_le_of_secant_upper hg hb h hw y.1⟩

/-- At the actual base optimizer, cap dominance means precisely equality
of the positive one-sided physical probe derivative with this optimizer's
probe value. It neither requires identical maximizing kernels nor assumes
that the negative derivative agrees. -/
theorem actual_probe_cap_dominance_iff_right_probe_slope (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    ActualProbeCapDominance Γ hb D ↔ ∀ w : ℝ, 0 < w →
      HasDerivWithinAt (fun t : ℝ => envelope β (physicalF Γ β) (t • probeMark hb w))
        (oscProbe β D w) (Ioi 0) 0 := by
  constructor
  · intro h w hw
    obtain ⟨Y,y,q⟩ := h w hw
    have e := le_antisymm q (y.2.1 D d)
    rw [← e]
    exact y.2.2.1
  · intro h w hw
    obtain ⟨Y,y⟩ := probe_cap_exists hg hb (physicalF_exact hg hb) w
    have e := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi (0:ℝ)) y.2.2.1 (h w hw)
    exact ⟨Y,y,e.le⟩

theorem original_fixed_law_of_signed_step_gate (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (r : ActualLeftFieldQuadratic Γ β D)
    (p : SecantUpper Γ hb D) : ExactFixedBetaPhysicalLaw hg hb D :=
  original_physical_of_quadratic_and_probe_dominance hg hb d l r
    ((actual_probe_cap_dominance_iff_secant_upper hg hb).2 p)

variable {n : ℕ}

theorem squared_block_displacement_meas (β : ℝ) (D : Kern) (n : ℕ) :
    Measurable (fun p : History n => ‖Qblock β p-D‖^2) := by
  have e : ∀ p : History n, ‖Qblock β p-D‖^2 =
      ∫ x, (crossQ β p p x-D x)^2 ∂clock2 := fun p =>
    distance_form β p D (Filter.EventuallyEq.rfl)
  simp_rw [e]
  have h : Measurable (fun z : History n × (ℝ × ℝ) =>
      (crossQ β z.1 z.1 z.2-D z.2)^2) :=
    ((cross_joint n β).sub ((Lp.stronglyMeasurable D).measurable.comp measurable_snd)).pow_const 2
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem signed_probe_deviation_subset_block_square (hb : 0 < β) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    {p : History n | ∃ w : ℝ, ε ≤ |oscProbe β (crossQ β p p) w-oscProbe β D w|}
      ⊆ {p | ε^2 ≤ ‖Qblock β p-D‖^2} := by
  rintro p ⟨w,hw⟩
  have e : oscProbe β (crossQ β p p) w = oscProbe β (Qblock β p) w := by
    rw [← finite_probe hb,← probe_pair hb,real_inner_comm]
  rw [e] at hw
  have q := hw.trans (probe_change hb (Qblock β p) D w)
  rw [dist_eq_norm] at q
  exact pow_le_pow_left₀ he.le q 2

theorem original_block_square_outer_bound (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    (annealed n Γ β).real {p | ε^2 ≤ ‖Qblock β p-D‖^2} ≤
      meanSquareBlock Γ β D n / ε^2 := by
  let f := fun p : History n => ‖Qblock β p-D‖^2
  have := annealed_prob hg hb.le n
  have hi : Integrable f (annealed n Γ β) := by
    apply Integrable.of_bound (squared_block_displacement_meas β D n).aestronglyMeasurable
      ((1+‖D‖)^2)
    filter_upwards with p
    have q : ‖Qblock β p‖ ≤ 1 := cross_unit β p p
    have hnorm := (norm_sub_le (Qblock β p) D).trans (add_le_add q (le_refl ‖D‖))
    change ‖‖Qblock β p-D‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have b := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : History n => sq_nonneg ‖Qblock β p-D‖) hi (ε^2)
  have c := annealed_integral hg hb.le hi
  change (∫ p, f p ∂annealed n Γ β) = meanSquareBlock Γ β D n at c
  rw [c] at b
  exact (le_div_iff₀' (by positivity : 0 < ε^2)).2 b

/-- The true disorder-averaged original Gibbs law gives an explicit
uniform outer tail bound for both signs and all real oscillator
frequencies. No assertion that the negative pressure derivative
matches the positive one is needed. -/
theorem original_all_signed_probe_outer_bound (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    (annealed n Γ β).real
      {p | ∃ w : ℝ, ε ≤ |oscProbe β (crossQ β p p) w-oscProbe β D w|} ≤
        meanSquareBlock Γ β D n / ε^2 := by
  have := annealed_prob hg hb.le n
  exact (measureReal_mono (signed_probe_deviation_subset_block_square hb n he)
    (measure_ne_top _ _)).trans (original_block_square_outer_bound hg hb n he)

/-- The same exact mean-square bound controls the disorder samples on
which the unmodified quenched Gibbs law shows any appreciable signed
probe deviation. Outer probability is sufficient on the two events. -/
theorem original_all_signed_probe_quenched_outer_bound (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ)
    {ε ζ : ℝ} (he : 0 < ε) (hz : 0 < ζ) :
    (disorder n).real {g : Sample n | ζ ≤ (gibbsLoops (energy g) Γ β).real
      {p | ∃ w : ℝ, ε ≤ |oscProbe β (crossQ β p p) w-oscProbe β D w|}} ≤
        meanSquareBlock Γ β D n / (ζ*ε^2) := by
  let A : Set (History n) := {p | ε^2 ≤ ‖Qblock β p-D‖^2}
  let G := fun g : Sample n => (gibbsLoops (energy g) Γ β).real A
  have hA : MeasurableSet A := measurableSet_le measurable_const (squared_block_displacement_meas β D n)
  have hG : Measurable G :=
    ((Measure.measurable_coe hA).comp ((joint_law hg hb.le).comp energy_meas)).ennreal_toReal
  have hI : Integrable G (disorder n) := by
    apply Integrable.of_bound hG.aestronglyMeasurable 1
    filter_upwards with g
    have := gibbs_probability (energy g) hg hb.le
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A) (measure_ne_top _ _)).trans_eq probReal_univ
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun g : Sample n => show 0 ≤ G g from measureReal_nonneg) hI ζ
  have hAv : (∫ g, G g ∂disorder n) = (annealed n Γ β).real A := (annealed_event hg hb.le hA).symm
  rw [hAv] at hM
  rw [mul_comm ζ (ε^2),← div_div]
  apply (le_div_iff₀' hz).2
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hz.le).trans
    (hM.trans (original_block_square_outer_bound hg hb n he))
  intro g hg'
  have := gibbs_probability (energy g) hg hb.le
  exact hg'.trans (measureReal_mono (signed_probe_deviation_subset_block_square hb n he)
    (measure_ne_top _ _))

theorem original_all_signed_probe_convergence (hg : 0 ≤ Γ) (hb : 0 < β)
    (m : ExactFixedBetaPhysicalLaw hg hb D) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (annealed n Γ β).real
      {p | ∃ w : ℝ, ε ≤ |oscProbe β (crossQ β p p) w-oscProbe β D w|}) atTop (𝓝 0) := by
  have h := m.2.2.2.1.div_const (ε^2)
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg) (fun n => original_all_signed_probe_outer_bound hg hb n he)

end SK
end
end
#print axioms SK.optimizer_probe_le_of_secant_upper
#print axioms SK.actual_probe_cap_dominance_iff_secant_upper
#print axioms SK.actual_probe_cap_dominance_iff_right_probe_slope
#print axioms SK.original_fixed_law_of_signed_step_gate
#print axioms SK.squared_block_displacement_meas
#print axioms SK.original_all_signed_probe_outer_bound
#print axioms SK.original_all_signed_probe_convergence
#print axioms SK.signed_probe_deviation_subset_block_square
#print axioms SK.original_block_square_outer_bound
#print axioms SK.original_all_signed_probe_quenched_outer_bound
