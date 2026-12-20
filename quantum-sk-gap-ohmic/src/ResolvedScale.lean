module
public import ResolvedBoundary


/-! Dens -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

open scoped Pointwise
def rho6 (μ : Measure ℝ) (w : ℝ) := (μ.rnDeriv volume w).toReal
def window6 (μ : Measure ℝ) (r x : ℝ) := rho6 μ (r*x)/r
def scaled6 (μ : Measure ℝ) (r : ℝ) := μ.map (fun w => w/r)
instance scaled6fin (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (scaled6 μ r) :=
  by unfold scaled6;infer_instance

theorem winNN6 (μ : Measure ℝ) (h : 0 < r) (x : ℝ) : 0 ≤ window6 μ r x :=
  div_nonneg ENNReal.toReal_nonneg h.le
theorem winMeas6 (μ : Measure ℝ) (r : ℝ) : Measurable (window6 μ r) :=
  (((Measure.measurable_rnDeriv _ _).ennreal_toReal).comp (show Measurable (fun x : ℝ => r*x)
    by fun_prop)).div_const r

theorem winInt6 (μ : Measure ℝ) [IsFiniteMeasure μ] (h : 0 < r) : Integrable (window6 μ r) := by
  have q : Integrable (rho6 μ) := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv _ _).aemeasurable
    (ne_top_of_le_ne_top (measure_ne_top μ _) Measure.lintegral_rnDeriv_le)
  exact ((integrable_comp_mul_left_iff _ h.ne').mpr q).div_const _

theorem winMass6 (a : μ ≪ volume) (h : 0 < r) (m : MeasurableSet A) :
    (∫ x in A, window6 μ r x) = (scaled6 μ r).real A/r^2 := by
  have j := Measure.setIntegral_comp_smul_of_pos volume (rho6 μ) A h
  have e : (r • A : Set ℝ) = (fun w => w/r) ⁻¹' A := by
    ext x;rw [Set.mem_smul_set_iff_inv_smul_mem₀ h.ne',Set.mem_preimage,smul_eq_mul,div_eq_inv_mul]
  rw [e,Module.finrank_self,pow_one,smul_eq_mul] at j
  simp only [smul_eq_mul] at j
  unfold window6
  rw [integral_div,j]
  unfold rho6 scaled6
  rw [Measure.setIntegral_toReal_rnDeriv a,measureReal_def,measureReal_def,Measure.map_apply (by fun_prop) m]
  ring

theorem winInterval6 (a : μ ≪ volume) (h : 0 < r) (l L : ℝ) :
    (∫ x in Set.Ioc l L, window6 μ r x) = μ.real (Set.Ioc (l*r) (L*r))/r^2 := by
  rw [winMass6 a h measurableSet_Ioc,measureReal_def,measureReal_def,scaled6,Measure.map_apply
    (by fun_prop) measurableSet_Ioc]
  congr 3
  ext w;simp [lt_div_iff₀ h,div_le_iff₀ h]

end Marked
end
end

/-! Poisson -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def blur6 (σ : Measure ℝ) (η x : ℝ) := ∫ w, poisson η w x ∂σ

theorem poisNN6 (h : 0 < η) (w x : ℝ) : 0 ≤ poisson η w x := by unfold poisson;positivity
theorem poisB6 (h : 0 < η) (w x : ℝ) : ‖poisson η w x‖ ≤ 1/η := by
  rw [Real.norm_of_nonneg (poisNN6 h _ _),poisson,div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg (x-w)]

theorem poisI6 (σ : Measure ℝ) [IsFiniteMeasure σ] (h : 0 < η) (x : ℝ) :
    Integrable (fun w => poisson η w x) σ :=
  (integrable_const _).mono' (Measurable.aestronglyMeasurable (by unfold poisson;fun_prop))
    (ae_of_all _ fun w => poisB6 h w x)

theorem blurNN6 (σ : Measure ℝ) (h : 0 < η) (x : ℝ) : 0 ≤ blur6 σ η x :=
  integral_nonneg fun w => poisNN6 h w x

theorem blurM6 (σ : Measure ℝ) [IsFiniteMeasure σ] (η : ℝ) : Measurable (blur6 σ η) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f:=fun x w => poisson η w x) (Measurable.stronglyMeasurable (by unfold Function.uncurry poisson;fun_prop)))

theorem blurB6 (σ : Measure ℝ) [IsFiniteMeasure σ] (h : 0 < η) (x : ℝ) :
    ‖blur6 σ η x‖ ≤ (1/η)*σ.real univ :=
  norm_integral_le_of_norm_le_const (μ:=σ) (ae_of_all _ fun w => poisB6 h w x)

theorem blurI6 (σ : Measure ℝ) [IsFiniteMeasure σ] (h : 0 < η) (v : volume A < ⊤) :
    IntegrableOn (blur6 σ η) A := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ];exact v⟩
  exact (integrable_const _).mono' (blurM6 σ η).aestronglyMeasurable (ae_of_all _ (blurB6 σ h))

theorem atPoint6 (η x r : ℝ) :
    ray6 (rect6 η x) r = Passive.point (r*η) (r*x) := by
  unfold ray6 rect6 Passive.point
  apply Complex.ext <;> simp [sq]
  ring

theorem blurDominates6 (μ : Measure ℝ) [IsFiniteMeasure μ] (h : 0 < η) (e : 0 < r) (v : 0 < x) :
    (delta6 μ (ray6 (rect6 η x) r)/r).im ≤ blur6 (scaled6 μ r) η x/r^2 := by
  have i := kernel_integrable μ (upper_point (mul_pos e h) (mul_pos e v))
  rw [atPoint6,delta6,Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,zero_sub,
    Passive.response,←imInt6 i,←integral_neg,←integral_div,
    blur6,scaled6,integral_map (by fun_prop) (Measurable.aestronglyMeasurable
      (by unfold poisson;fun_prop)),←integral_div]
  apply integral_mono (i.im.neg.div_const _) ((integrable_map_measure
    (Measurable.aestronglyMeasurable (by unfold poisson;fun_prop)) (by fun_prop)).mp
      (poisI6 (scaled6 μ r) h x) |>.div_const _)
  intro w
  change -(Passive.kernel (Passive.point (r*η) (r*x)) w).im/r ≤ poisson η (w/r) x/r^2
  simp only [reflected (mul_pos e h) (mul_pos e v),Passive.diff,sub_div]
  apply le_trans (sub_le_self _ (div_nonneg (poisNN6 (mul_pos e h) _ _) e.le))
  unfold poisson
  apply le_of_eq
  have d : 0 < (r*x-w)^2+(r*η)^2 := by positivity
  have j : 0 < (x-w/r)^2+η^2 := by positivity
  field_simp

end Marked
end
end


#check Marked.winNN6
#print axioms Marked.winNN6
#check Marked.winMeas6
#print axioms Marked.winMeas6
#check Marked.winInt6
#print axioms Marked.winInt6
#check Marked.winMass6
#print axioms Marked.winMass6
#check Marked.winInterval6
#print axioms Marked.winInterval6
#check Marked.poisNN6
#print axioms Marked.poisNN6
#check Marked.poisB6
#print axioms Marked.poisB6
#check Marked.poisI6
#print axioms Marked.poisI6
#check Marked.blurNN6
#print axioms Marked.blurNN6
#check Marked.blurM6
#print axioms Marked.blurM6
#check Marked.blurB6
#print axioms Marked.blurB6
#check Marked.blurI6
#print axioms Marked.blurI6
#check Marked.atPoint6
#print axioms Marked.atPoint6
#check Marked.blurDominates6
#print axioms Marked.blurDominates6
