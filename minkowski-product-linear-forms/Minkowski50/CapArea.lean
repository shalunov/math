module

public import Minkowski50.SphereSlice
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

lemma latit_sq {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : latit x ^ 2 = 1-x^2 := by
  apply Real.sq_sqrt
  rcases h with ⟨h1,h2⟩
  nlinarith

lemma latit_integral (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∫ t in a..1, t * latit t^n) = latit a^(n+2)/((n:ℝ)+2) := by
  have hc := latit_cont
  let F := fun t => -latit t^(n+2)/((n:ℝ)+2)
  have hd : ∀ t ∈ Ioo a 1, HasDerivAt F (t*latit t^n) t := by
    intro t ht
    have hp : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
    have hpos : 0 < latit t := by
      apply Real.sqrt_pos_of_pos
      nlinarith [ht.1,ht.2]
    convert! (((latit_diff hp).pow (n+2)).neg.div_const ((n:ℝ)+2)) using 1
    rw [show n+2-1 = n+1 by omega,pow_succ,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha'.le
    (f:=F) (by unfold F; fun_prop) hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  have h1 : latit 1 = 0 := by norm_num [latit]
  rw [h1,zero_pow (by omega),neg_zero,zero_div,zero_sub,neg_div,neg_neg]

lemma cap_tangent {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (z : ℝ) :
    t * (t^2-a^2) * (2*(1-z)-t^2) ≤ 2*(1-z)^2*(t-a) := by
  have ht' := ha.trans_le ht
  apply (mul_le_mul_iff_right₀ ht').mp
  have hs : 0 ≤ t^2-a^2 := by nlinarith
  nlinarith only [mul_nonneg (sq_nonneg (t-a)) (sq_nonneg (1-z)),
    mul_nonneg hs (sq_nonneg (t^2 - (1-z)))]

def betaR (n : ℕ) : ℝ := ((n:ℝ)+2)/(n+6)
lemma betaR_nn (n : ℕ) : 0 ≤ betaR n := by unfold betaR; positivity
lemma betaR_lt (n : ℕ) : betaR n < 1 := (div_lt_one (by positivity)).mpr (by linarith)

def tangentPoly (n : ℕ) (S z t : ℝ) :=
  ((1-2*z)*S)*(t * latit t^n) + (S-(1-2*z))*(t * latit t^(n+2)) - t * latit t^(n+4)

lemma tangentPoly_le (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a 1) (z : ℝ) :
    tangentPoly n (latit a^2) z t ≤ 2*(1-z)^2*((t-a)*latit t^n) := by
  have h1 : t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have h2 : a ∈ Icc (-1:ℝ) 1 := ⟨by linarith,ht.1.trans ht.2⟩
  have hp := mul_le_mul_of_nonneg_right (cap_tangent ha ht.1 z) (pow_nonneg (latit_nn t) n)
  unfold tangentPoly
  rw [pow_add (latit t) n 2,pow_add (latit t) n 4,
    show latit t ^ 4 = (latit t^2)^2 by ring,latit_sq h1,latit_sq h2]
  linarith only [hp]

lemma continuous_tangentPoly (n : ℕ) (S z : ℝ) : Continuous (tangentPoly n S z) := by
  have hc := latit_cont
  unfold tangentPoly
  fun_prop

lemma tangentPoly_integral (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let z := betaR n * latit a^2
    ∫ t in a..1, tangentPoly n (latit a^2) z t =
      2*(1-z)*latit a^(n+4)/(((n:ℝ)+2)*(n+4)) := by
  dsimp only
  have hc := latit_cont
  unfold tangentPoly
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    latit_integral _ ha ha',latit_integral _ ha ha',latit_integral _ ha ha',
    pow_add (latit a) (n+2) 2,pow_add (latit a) (n+4) 2,
    show n+4 = (n+2)+2 by omega,pow_add (latit a) (n+2) 2]
  unfold betaR
  push_cast
  field_simp
  ring

lemma cap_base (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    latit a^(n+4) ≤ ((n:ℝ)+2)*(n+4)*(1-betaR n*latit a^2) *
      (∫ x in (-1:ℝ)..1, max (x-a) 0 * latit x^n) := by
  have hc := latit_cont
  let z := betaR n * latit a^2
  let f := fun x => max (x-a) 0 * latit x^n
  have hcf : Continuous f := by unfold f; fun_prop
  have h2 : z < 1 := (mul_le_of_le_one_right (betaR_nn n)
    (pow_le_one₀ (latit_nn a) (latit_le a))).trans_lt (betaR_lt n)
  have hz : 0 < 1-z := sub_pos.mpr h2
  have h3 : (∫ t in a..1, tangentPoly n (latit a^2) z t) ≤
      ∫ t in a..1, 2*(1-z)^2*f t := by
    apply intervalIntegral.integral_mono_on ha'.le
      ((continuous_tangentPoly _ _ _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    unfold f
    rw [max_eq_left (sub_nonneg.mpr ht.1)]
    exact tangentPoly_le n ha ht z
  rw [intervalIntegral.integral_const_mul,tangentPoly_integral n ha ha'] at h3
  have h4 : (∫ t in a..1, f t) ≤ (∫ t in (-1:ℝ)..1, f t) := by
    apply intervalIntegral.integral_mono_interval (by linarith) ha'.le le_rfl _
      (hcf.intervalIntegrable _ _)
    exact Eventually.of_forall (fun x => mul_nonneg (le_max_right _ _)
      (pow_nonneg (latit_nn x) _))
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h6 := (div_le_iff₀ (by positivity)).mp h5
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(1-z) by positivity)).mp
  change 2*(1-z)*latit a^(n+4) ≤ 2*(1-z)*
    (((n:ℝ)+2)*(n+4)*(1-z)*(∫ x in (-1:ℝ)..1, f x))
  convert! h6 using 1
  ring

end Inhomogeneous
end
