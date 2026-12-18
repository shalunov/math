module

public import Paper3.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Paper3.FrozenUpper
variable {n : ℕ}
def physical_feature (p : ℕ) (x : Spin n) : EuclideanSpace ℝ (Word n p) :=
    WithLp.toLp 2 (fun w => Real.sqrt (2/(n:ℝ)) * coeff x w)
theorem feature_gram (hn : 0 < n) (p : ℕ) (x y : Spin n) :
    inner ℝ (physical_feature p x) (physical_feature p y) = overlap x y ^ p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real]
  change (∑ w : Word n p, Real.sqrt (2/(n:ℝ))*coeff y w * (Real.sqrt (2/(n:ℝ))*coeff x w)) = _
  have h (w : Word n p) :
    Real.sqrt (2/(n:ℝ))*coeff y w * (Real.sqrt (2/(n:ℝ))*coeff x w) =
    (2/(n:ℝ))*(coeff x w*coeff y w) := by
    rw [show Real.sqrt (2/(n:ℝ))*coeff y w * (Real.sqrt (2/(n:ℝ))*coeff x w) =
      Real.sqrt (2/(n:ℝ))^2*(coeff x w*coeff y w) by ring,Real.sq_sqrt (by positivity)]
  simp_rw [h]
  rw [← Finset.mul_sum,Paper3.gram]
  field_simp
theorem feature_unit (hn : 0 < n) (p : ℕ) (x : Spin n) : ‖physical_feature p x‖ = 1 := by
  have h := feature_gram hn p x x
  rw [real_inner_self_eq_norm_sq,overlap_self hn,one_pow] at h
  nlinarith [norm_nonneg (physical_feature p x)]
#print axioms feature_gram
#print axioms feature_unit
end Paper3.FrozenUpper
