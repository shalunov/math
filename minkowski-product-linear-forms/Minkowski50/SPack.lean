module

public import Minkowski50.Cone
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

def pressure {d : ℕ} (t : ℝ) (x : Euc d) (y : Sph d) : ℝ :=
  max (1-2*dist x (t • (y:Euc d))^2) 0

lemma pressure_int {d : ℕ} (t : ℝ) (x : Euc d) : Integrable (pressure t x) (area d) :=
  area_integrable (by unfold pressure; fun_prop)

lemma pressure_decomp {d : ℕ} (x : Euc d) (y : Sph d) {t : ℝ} (ht : 0 < t) (hx : 0 < ‖x‖) :
    pressure t x y =
      4*‖x‖*t*max (⟪‖x‖⁻¹ • x,(y:Euc d)⟫-alpha ‖x‖ t) 0 := by
  unfold pressure alpha
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,dist_eq_norm,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,normS,Real.norm_eq_abs,abs_of_pos ht]
  congr 1
  field_simp
  ring

lemma pressure_bound {d s : ℕ} {t w : ℝ} (hd : 3 ≤ d) (ht : 0 < t)
    (hw : 0 ≤ w) {x : Euc d} (hx : 1 ≤ ‖x‖) (he : Edge d s ‖x‖ t w) :
    (‖x‖^s)⁻¹ * (area d).real univ ≤ w * ∫ y, pressure t x y ∂area d := by
  have hx' : 0 < ‖x‖ := by linarith
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne']
  have h0 := he.1
  have he' := (edge_iff (by omega : 0 < d) hx ht hw h0).mp he
  have ha := alpha_pos hx ht
  have ha' : alpha ‖x‖ t < 1 := by rw [coast_eq] at h0; nlinarith
  have hs := sphere_estimate hd hv ha ha'
  rw [← coast_eq] at hs
  have hi : 0 ≤ (∫ y : Sph d, max (⟪‖x‖⁻¹ • x,(y:Euc d)⟫-alpha ‖x‖ t) 0 ∂area d) :=
    integral_nonneg (fun _ => le_max_right _ _)
  have hle := hs.trans (mul_le_mul_of_nonneg_right he' hi)
  simp_rw [pressure_decomp x _ ht hx']
  rw [integral_const_mul,inv_mul_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < √(coast ‖x‖ t)^(d+1) by positivity)).mp
  convert! hle using 1
  ring

lemma slab_uniform {ι : Type*} {d s : ℕ} {t w : ℝ} (hd : 3 ≤ d) (ht : 0 < t)
    (hw : 0 ≤ w) (V : Finset ι) (f : ι → Euc d)
    (hsep : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 1 ≤ dist (f i) (f j))
    (hn : ∀ x ∈ V, 1 ≤ ‖f x‖)
    (hedge : ∀ x ∈ V, Edge d s ‖f x‖ t w) :
    (∑ x ∈ V, (‖f x‖^s)⁻¹) ≤ w := by
  have hA : 0 < (area d).real univ := by
    rw [area_total (by omega)]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (ballV_pos _)
  apply (mul_le_mul_iff_left₀ hA).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ V, w * ∫ y, pressure t (f x) y ∂area d :=
      Finset.sum_le_sum (fun x hx => pressure_bound hd ht hw (hn x hx) (hedge x hx))
    _ = w * ∫ y, (∑ x ∈ V, pressure t (f x) y) ∂area d := by
      rw [← Finset.mul_sum,integral_finsetSum V (fun i _ => pressure_int t (f i))]
    _ ≤ w * ∫ _y : Sph d, (1:ℝ) ∂area d := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply integral_mono (integrable_finsetSum V (fun i _ => pressure_int t (f i))) (integrable_const _)
      intro y
      have h := packing V f (t • (y:Euc d)) 1 one_pos (by
        intro i hi j hj hne
        have hh := hsep i hi j hj hne
        nlinarith)
      simpa only [pressure, dist_comm (t • (y:Euc d))] using h
    _ = _ := by rw [integral_const,smul_eq_mul,mul_one]

end Inhomogeneous
end
