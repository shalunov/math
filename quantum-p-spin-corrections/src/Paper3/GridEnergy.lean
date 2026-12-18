module

public import Paper3.EnergyLaw
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {k : ℕ}
theorem corr_err (ν : Measure Loop) [IsProbabilityMeasure ν] (k : ℕ) (z : Time) :
    |corr ν (Thermo.sample k z)-corr ν z| ≤ ∫ x, err k x z ∂ν := by
  rw [abs_sub_comm,corr,corr,← integral_sub ((pair_site _).int _) ((pair_site _).int _)]
  exact abs_integral_le_integral_abs

theorem grid_point (ν : Measure Loop) [IsProbabilityMeasure ν] (p : ℕ) (hn : 0 < n)
    (w : Paths n) (z : Time)
    (hg : |q w (Thermo.sample k z) - corr ν (Thermo.sample k z)| ≤ 2*δ) :
    |n*(q w z ^ p-corr ν z ^ p)| ≤ (p:ℝ)*
      (((∑ i, err k (w i) z) + n*(2*δ)) + n*(∫ x, err k x z ∂ν)) := by
  have hh := (abs_pow_sub_pow_le (q w z) (corr ν z) p).trans
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (q_bd _ _) ((corr_unit ν).2 z))))
  have hq := distance (y:=fun z => corr ν (Thermo.sample k z)) hn w z hg
  have ht := (abs_sub_le (q w z) (corr ν (Thermo.sample k z)) (corr ν z)).trans
    (add_le_add le_rfl (corr_err ν k z))
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add] at hu
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc,mul_comm _ (p:ℝ)]
  exact mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left hq _)) (Nat.cast_nonneg _)

def modulusE (β : ℝ) (p : ℕ) (δ : ℝ) :=
  (p:ℝ)*((δ+(area β).real Set.univ*(2*δ))+δ)/4

theorem accuracy (β : ℝ) (p : ℕ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ modulusE β p δ ≤ ε := by
  have h : Continuous (modulusE β p) := by unfold modulusE; fun_prop
  obtain ⟨x,hx,hp⟩ := ((((h.tendsto 0).eventually_le_const
    (by simpa [modulusE] using hε : modulusE β p 0 < ε))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)) |>.exists
  exact ⟨x,hp,hx⟩

theorem grid_estimate (ν : Measure Loop) [IsProbabilityMeasure ν] (p : ℕ) (hn : 0 < n)
    (w : Paths n) (hg : ∀ j, |q w (locate k j) - corr ν (locate k j)| ≤ 2*δ)
    (hw : total (Thermo.loss β k) w ≤ n*δ) (hv : (∫ x, Thermo.loss β k x ∂ν) ≤ δ) :
    |actionCov p β w w/2-n*energyP p β ν| ≤ n*modulusE β p δ := by
  have h₁ := (q_power w p).int (area β)
  have h₂ := (corr_power ν p).int (area β)
  have h₃ := sum_int β (err_joint k) w
  have h₄ : Integrable (fun z => ∫ x, err k x z ∂ν) (area β) :=
    (B.int (ν.prod (area β)) (err_joint k)).integral_prod_right
  have h₅ : Integrable (fun _ => (n:ℝ)*(2*δ)) (area β) := integrable_const _
  have hh := abs_integral_le_integral_abs.trans (integral_mono
    (((h₁.sub h₂).const_mul (n:ℝ)).abs)
    (((h₃.add h₅).add (h₄.const_mul (n:ℝ))).const_mul (p:ℝ))
    (fun z => grid_point ν p hn w z (hg (grid k z))))
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  rw [integral_const_mul,integral_sub h₁ h₂,integral_const_mul,
    integral_add (f:=fun z => (∑ i, err k (w i) z) + n*(2*δ)) (h₃.add h₅) (h₄.const_mul (n:ℝ)),integral_add h₃ h₅,integral_const,
    smul_eq_mul,integral_const_mul,grid_mean,← total_site β (err_joint k)] at hh
  rw [cov_integral,energyP,show (n:ℝ)/4*(∫ z, q w z^p ∂area β) -
    n*((∫ z, corr ν z ^ p ∂area β)/4) =
    n*((∫ z, q w z^p ∂area β)-(∫ z, corr ν z^p ∂area β))/4 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),modulusE]
  unfold Thermo.loss at hw hv hh
  have hb := add_le_add (add_le_add_left hw ((area β).real Set.univ*(n*(2*δ))))
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n))
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p)]
end Paper3.Lap
