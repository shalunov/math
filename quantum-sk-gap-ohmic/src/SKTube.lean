module
public import SKSampleTube

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Complex Metric
def Dn (n : ℕ) (Γ β h a : ℝ) (z : ℂ) :=
  ∫ J, thermalD (potential J) Γ β h a z ∂bondLaw n

def MSn (n : ℕ) (Γ β h a : ℝ) :=
  ∫ J, displacement (potential J) Γ β h a ∂bondLaw n

def slab (β h a : ℝ) := {z : ℂ | 0 ≤ z.im ∧ z.im*(h+a) ≤ β}
def tube (β h a : ℝ) := {z : ℂ | 0 < z.im ∧ z.im*(h+a) < β}

theorem tube_sub (β h a : ℝ) : tube β h a ⊆ slab β h a :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem open_tube (β h a : ℝ) : IsOpen (tube β h a) :=
  (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (continuous_im.mul continuous_const) continuous_const)

theorem thermal_entire (d : Cube n → ℝ) (Γ β h a : ℝ) :
    Differentiable ℂ (thermalD d Γ β h a) :=
  ((FD d Γ β h a).sub (FD d Γ β 0 a)).div_const _

theorem thermal_cont (n : ℕ) (Γ β h a : ℝ) (z : ℂ) :
    Continuous (fun J : Bonds n => thermalD (potential J) Γ β h a z) :=
  ((FC n Γ β h a z).sub (FC n Γ β 0 a z)).div_const _

theorem diff_meas (n : ℕ) (Γ β h a : ℝ) (z : ℂ) :
    Measurable (fun J : Bonds n => deriv (thermalD (potential J) Γ β h a) z) := by
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℂ))
    (f := fun u J => u⁻¹ • (thermalD (potential J) Γ β h a (z+u) -
        thermalD (potential J) Γ β h a z)) (fun u =>
          ((continuous_const (y := u⁻¹)).smul ((thermal_cont n Γ β h a (z+u)).sub
            (thermal_cont n Γ β h a z))).measurable) ?_
  exact tendsto_pi_nhds.mpr fun J =>
    (thermal_entire (potential J) Γ β h a z).hasDerivAt.tendsto_slope_zero

variable (hn : 0 < n) (Γ : ℝ) {β h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a)
include hn hh ha

theorem tube_int {z : ℂ} (hz : z ∈ slab β h a) :
    Integrable (fun J => thermalD (potential J) Γ β h a z) (bondLaw n) :=
  (integrable_const (1:ℝ)).mono' (thermal_cont n Γ β h a z).aestronglyMeasurable
    (Eventually.of_forall fun J => bound_D hn (potential J) Γ hh ha hz.1 hz.2)

theorem tube_bound {z : ℂ} (hz : z ∈ slab β h a) : ‖Dn n Γ β h a z‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have p := (tube_int hn Γ hh ha hz).norm
  exact (integral_mono p (integrable_const (1:ℝ)) (fun J =>
    bound_D hn _ Γ hh ha hz.1 hz.2)).trans_eq (by simp)

theorem tube_cont :
    ContinuousOn (Dn n Γ β h a) (slab β h a) :=
  continuousOn_of_dominated
    (F := fun z J => thermalD (potential J) Γ β h a z)
    (fun z _ => (thermal_cont n Γ β h a z).aestronglyMeasurable)
    (fun _ hz => Eventually.of_forall fun _ => bound_D hn _ Γ hh ha hz.1 hz.2)
    (integrable_const (1:ℝ))
    (Eventually.of_forall fun _ => (thermal_entire _ Γ β h a).continuous.continuousOn)

theorem tube_holo :
    DifferentiableOn ℂ (Dn n Γ β h a) (tube β h a) := by
  intro z hz
  obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp (open_tube β h a) z hz
  have hp := half_pos hr
  let F (w : ℂ) (J : Bonds n) := thermalD (potential J) Γ β h a w
  have cap : ∀ᵐ J ∂bondLaw n, ∀ w ∈ ball z (r/2), ‖deriv (F · J) w‖ ≤ 1/(r/2) := by
    filter_upwards with J
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp
      (thermal_entire _ Γ β h a).diffContOnCl
    intro v hv
    have mem : v ∈ tube β h a := b (show v ∈ ball z r from by
      rw [mem_ball]
      rw [mem_sphere] at hv
      rw [mem_ball] at hw
      linarith [dist_triangle v w z])
    exact bound_D hn _ Γ hh ha mem.1.le mem.2.le
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun w J => deriv (F · J) w)
    (ball_mem_nhds z hp)
    (Eventually.of_forall fun w => (thermal_cont n Γ β h a w).aestronglyMeasurable)
    (tube_int hn Γ hh ha (tube_sub _ _ _ hz))
    (diff_meas n Γ β h a z).aestronglyMeasurable cap (integrable_const (1/(r/2)))
    (Eventually.of_forall fun J w _ => (thermal_entire (potential J) Γ β h a w).hasDerivAt)
  exact e.2.differentiableAt.differentiableWithinAt

theorem annealed_defect (hg : 0 ≤ Γ) (he : h+a ≤ β) :
    Integrable (fun J => displacement (potential J) Γ β h a) (bondLaw n) ∧
    (MSn n Γ β h a : ℂ) = -4 * Dn n Γ β h a I := by
  have hi : I ∈ slab β h a := by simp [slab,he]
  have hint := (tube_int hn Γ hh ha hi).const_mul (-4 : ℂ)
  have : Integrable (fun J => ((displacement (potential J) Γ β h a : ℝ) : ℂ)) (bondLaw n) :=
    hint.congr (Eventually.of_forall fun _ => (same_path_defect _ hg hh ha he).symm)
  refine ⟨this.re,?_⟩
  rw [MSn,← integral_complex_ofReal,Dn,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun J => same_path_defect _ hg hh ha he)

-- REPORTS
end SK
end
end
#check SK.tube_sub
#print axioms SK.tube_sub
#check SK.open_tube
#print axioms SK.open_tube
#check SK.thermal_entire
#print axioms SK.thermal_entire
#check SK.thermal_cont
#print axioms SK.thermal_cont
#check SK.diff_meas
#print axioms SK.diff_meas
#check SK.tube_int
#print axioms SK.tube_int
#check SK.tube_bound
#print axioms SK.tube_bound
#check SK.tube_cont
#print axioms SK.tube_cont
#check SK.tube_holo
#print axioms SK.tube_holo
#check SK.annealed_defect
#print axioms SK.annealed_defect
