module
public import SKRingCurvature

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

variable {t M : ℝ}

theorem field_lip (β : ℝ) (a : 0 < t) (b : t < 1) (l : ‖K-D‖ ≤ M*|t-1|) :
    ‖ringField β t K - ringField β 1 D‖ ≤ (β^2/2*M+β^2*‖D‖)*(1-t) := by
  let x := 2*circleScale β t
  let y := 2*circleScale β 1
  have u : 0 ≤ x := by unfold x circleScale;positivity
  have v : y-x = β^2/2*(1+t)*(1-t) := by unfold x y circleScale; ring
  have w : x ≤ y := sub_nonneg.mp (by rw [v];exact mul_nonneg (by positivity) (by linarith))
  rw [abs_of_neg (sub_neg.mpr b),neg_sub] at l
  change ‖x • K-y • D‖ ≤ _
  rw [show x • K-y • D = x • (K-D)+(x-y) • D by rw [smul_sub,sub_smul];abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg u,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr w),v]
  have i := mul_le_mul w l (norm_nonneg _) (u.trans w)
  have j : β^2/2*(1+t)*(1-t) ≤ β^2*(1-t) := by
    have h := mul_le_mul_of_nonneg_left (by linarith : 1+t ≤ 2) (sq_nonneg β)
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr b.le)]
  rw [show y = β^2/2 by unfold y circleScale;ring] at i
  linarith [mul_le_mul_of_nonneg_right j (norm_nonneg D)]

theorem contact_secant (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (a : 0 < t) (b : t < 1) (q : K ∈ ampCenters Γ β t)
    (r : ‖ringField β t K-ringField β 1 D‖ ≤ M*(1-t)) (u : M*(1-t) ≤ 1) :
    slope (circleScale β) 1 t * ‖D‖^2 - 2*M^2*(1-t) ≤ slope (ampLimit Γ β) 1 t := by
  have z := tangent_ceiling hg hb d l (r.trans u)
  have f := amplitude_upper hg hb a q
  have p := pow_le_pow_left₀ (norm_nonneg _) r 2
  have w := mul_nonneg (show 0 ≤ circleScale β t by unfold circleScale;positivity)
    (sq_nonneg ‖K-D‖)
  rw [norm_sub_sq_real] at w
  rw [inner_sub_left,show inner ℝ (ringField β t K) D = 2*circleScale β t * inner ℝ K D from
    real_inner_smul_left .., show inner ℝ (ringField β 1 D) D = 2*circleScale β 1 * ‖D‖^2 by
    rw [ringField,real_inner_smul_left,real_inner_self_eq_norm_sq]] at z
  rw [slope_def_field,slope_def_field,amp_one hg hb d,
    le_div_iff_of_neg (sub_neg.mpr b),sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _
      (sub_ne_zero.mpr b.ne)]
  linarith

-- REPORTS
end SK
end
end
#check SK.field_lip
#print axioms SK.field_lip
#check SK.contact_secant
#print axioms SK.contact_secant
