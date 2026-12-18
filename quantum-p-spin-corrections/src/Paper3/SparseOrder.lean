module

public import Paper3.WitnessRate
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {k : ℕ} {D : ℝ}

structure Valid (t : ℝ) (k : ℕ) (D : ℝ) (p : ℕ) : Prop where
  threshold : 0 < t
  size : 0 < k
  scale : 0 < D
  order : 0 < p
  room : 4*(k+1:ℝ)*(D/p) < 1
  negative : exponent k D t (k*D/p) < 0

theorem choose_k (ht : 0 < t) :
    ∃ k : ℕ, 0 < k ∧ Real.log 2 < (k+1:ℝ)*t^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 2/t^2)
  refine ⟨k,?_,?_⟩
  · have h := (div_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) (pow_pos ht 2)).trans hk
    exact_mod_cast h
  exact (div_lt_iff₀ (pow_pos ht 2)).mp (by linarith)

theorem choose_scale (hk : Real.log 2 < (k+1:ℝ)*t^2) :
    ∀ᶠ D : ℝ in atTop, 0 < D ∧ exponent k D t 0 < 0 := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hh : Tendsto (fun D => row k D) atTop (𝓝 1) := by
    simpa only [row,add_zero,mul_zero] using ((he.const_mul (k:ℝ)).const_add 1)
  have hu := (tendsto_const_nhds (x:=(k+1:ℝ)*t^2)).div hh one_ne_zero
  rw [div_one] at hu
  filter_upwards [eventually_gt_atTop 0,hu.eventually_const_lt hk] with D hD h
  refine ⟨hD,?_⟩
  simpa [exponent,High.h,sub_neg] using h

theorem choose_p (ht : 0 < t) (hk : 0 < k) (hD : 0 < D) (he : exponent k D t 0 < 0) :
    ∀ᶠ p : ℕ in atTop, Valid t k D p := by
  have hh : Tendsto (fun p : ℕ => D/p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hh.const_mul (4*(k+1:ℝ))
  rw [mul_zero] at hu
  have hv : Continuous (exponent k D t) :=
    ((continuous_const.add (continuous_const.mul entropy_cont)).sub continuous_const)
  have hx : Tendsto (fun p : ℕ => k*D/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hu.eventually_lt_const zero_lt_one,
    ((hv.tendsto 0).comp hx).eventually_lt_const he] with p hp h₁ h₂
  exact ⟨ht,hk,hD,hp,h₁,h₂⟩

theorem parameters (ht : 0 < t) :
    ∃ (k : ℕ) (D : ℝ), Real.log 2 < (k+1:ℝ)*t^2 ∧ ∀ᶠ p : ℕ in atTop, Valid t k D p := by
  obtain ⟨k,hk,hs⟩ := choose_k ht
  obtain ⟨D,hD,he⟩ := (choose_scale hs).exists
  exact ⟨k,D,hs,choose_p ht hk hD he⟩

theorem Valid.width (h : Valid t k D p) :
    ∀ᶠ n : ℕ in atTop, 2*(2*(k+1)*spacing D n p) < n := by
  have hh := (spacing_limit h.scale h.order).const_mul (4*(k+1:ℝ))
  filter_upwards [eventually_gt_atTop 0,hh.eventually_lt_const h.room] with n hn he
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<n),one_mul] at he
  have e : (2:ℕ)*(2*(k+1)*spacing D n p)=4*(k+1)*spacing D n p := by ring
  rw [e]
  exact_mod_cast he

theorem Valid.rate (h : Valid t k D p) :
    Tendsto (fun n : ℕ => exponent k D t ((k*spacing D n p+1:ℕ)/(n:ℝ))) atTop
      (𝓝 (exponent k D t (k*D/p))) := by
  have hv : Continuous (exponent k D t) :=
    ((continuous_const.add (continuous_const.mul entropy_cont)).sub continuous_const)
  exact (hv.tendsto _).comp (radius_limit k h.scale h.order)
end Paper3.Cut
