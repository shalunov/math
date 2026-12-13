module

public import Minkowski50.Discount
public import Minkowski50.HerFinish
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}
open Cert

lemma capCost_sq (d s : ℕ) : ((s:ℝ)*capCost d)^2 = tailCost d s π := by
  unfold capCost tailCost
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (√2), Nat.mul_comm d 2,pow_mul,
     sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),sq_sqrt (by positivity)]
  ring

theorem tail_all : TailBound := by
  intro d s hd hs r w hr hw hcost V hv hh
  let p := s-d
  have hp : 0 < p := by unfold p; omega
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hr' : 0 < r := by linarith
  have hc := capCost_pos d
  have h1 : (s:ℝ)*capCost d ≤ w*p*r^p := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [capCost_sq,mul_pow,mul_pow,← pow_mul r p,Nat.mul_comm p 2]
    exact hcost
  have hk : ∀ t : ℝ, r ≤ t → (0:ℝ) +
      ((V.filter (fun x => ‖x‖ ≤ t)).card:ℝ) ≤ capCost d*t^d := by
    intro t ht
    rw [zero_add]
    exact count_cap (by omega) (hr.trans ht) (hv.mono (Finset.filter_subset _ _))
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have h := discount_sum (p:=p) (s:=s) (d:=d) (by unfold p; omega) hc.le (fun x => ‖x‖) V
    0 r hr' hh hk
  rw [zero_mul,zero_add] at h
  apply (mul_le_mul_iff_right₀ hp').mp
  refine h.trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (p:ℝ) w]
  exact h1


theorem product50_of_three_inputs
    (ho : ∀ n, 1 ≤ n → n ≤ 50 → OrbitStability n)
    (g : Geometry stableCases) (hf : Smooth stableCases) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_kernel_certificate ho g hermite50 hf slab_all tail_all

end Inhomogeneous
end
