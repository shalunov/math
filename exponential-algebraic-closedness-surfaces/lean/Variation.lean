module
public import Contact
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

/-- The primitive of the logarithmic derivative, normalized at zero.
No global choice of a branch of the argument is involved. -/
theorem primitive_log {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hn : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (F z).re = Real.log ‖h z‖ - Real.log ‖h 0‖ := by
  have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨F,hF₀,hF⟩ := ((hd.deriv isOpen_ball).div hd hn).isExactOn_ball.with_val_at 0 0
  let g := fun z => h z * Complex.exp (-F z)
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt g 0 z := by
    have hh := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hu := hh.mul (hF z hz).neg.cexp
    convert hu using 1
    have hx := hn z hz
    simp only [Pi.div_apply]
    field_simp
    ring
  have hg' : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨F,fun z hz => (hF z hz).differentiableAt.differentiableWithinAt,hF₀,?_⟩
  intro z hz
  have he := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected hg' (fun z hz => (hg z hz).deriv) hz h₀
  have he' := congrArg (fun w => Real.log ‖w‖) he
  simp only [g,hF₀,neg_zero,Complex.exp_zero,mul_one,norm_mul,Complex.norm_exp,
    Complex.neg_re,Real.log_mul (norm_ne_zero_iff.mpr (hn z hz)) (Real.exp_pos _).ne',
    Real.log_exp] at he'
  linarith

/-- Holomorphic functions with bounded real part have quantitatively
small second symmetric differences compared with a linear corner. -/
theorem second_difference {F : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ F (ball 0 1)) (h0 : F 0 = 0)
    (hm : ∀ z ∈ ball (0 : ℂ) 1, (F z).re ≤ M)
    {t : ℂ} (ht : ‖t‖ < 1/2) :
    (F t).re + (F (-t)).re ≤ 32 * M * ‖t‖ ^ 2 := by
  have hr : (0 : ℝ) < 1/2 := by norm_num
  have h₀ : (0 : ℂ) ∈ ball 0 (1/2) := mem_ball_self hr
  have hsub : ball (0 : ℂ) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hb : MapsTo F (ball 0 (1/2)) (closedBall (F 0) (2*M)) := by
    intro z hz
    rw [h0,mem_closedBall_zero_iff]
    refine (Complex.borelCaratheodory_zero hM hd (fun u hu => hm u hu)
      one_pos (hsub hz) h0).trans ?_
    have hx := mem_ball_zero_iff.mp hz
    apply (div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)).mpr
    nlinarith [mul_pos hM (show 0 < 1 - 2*‖z‖ by linarith)]
  let D := dslope F 0
  have hd' := hd.mono hsub
  have hD : DifferentiableOn ℂ D (ball 0 (1/2)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h₀)).mpr hd'
  have hbd (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1/2)) : ‖D z‖ ≤ 4*M := by
    refine (Complex.norm_dslope_le_div_of_mapsTo_ball hd' hb hz).trans ?_
    linarith
  have hbD : MapsTo D (ball 0 (1/2)) (closedBall (D 0) (8*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le ..).trans (by linarith [hbd z hz,hbd 0 h₀])
  have he (z : ℂ) (hz : ‖z‖ < 1/2) : (F z - z * D 0).re ≤ 16*M*‖z‖^2 := by
    have hw := Complex.dist_le_div_mul_dist_of_mapsTo_ball hD hbD
      (mem_ball_zero_iff.mpr hz)
    rw [dist_zero_right,dist_eq_norm_sub] at hw
    have eq : z * D z = F z := by simpa [smul_eq_mul,h0,D] using sub_smul_dslope F 0 z
    rw [← eq,← mul_sub]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg z)).trans (le_of_eq (by ring))
  have h₁ := he t ht
  have h₂ := he (-t) (by simpa only [norm_neg] using ht)
  rw [neg_mul,norm_neg,Complex.sub_re,Complex.neg_re] at h₂
  rw [Complex.sub_re] at h₁
  linarith
end EAC.ResultI
end
