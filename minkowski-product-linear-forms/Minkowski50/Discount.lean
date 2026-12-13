module

public import Minkowski50.Slab
public import Minkowski50.LiftTail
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

lemma power_drop_base (p : ℕ) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    p*(1-x)*x^p ≤ 1-x^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := mul_le_mul_of_nonneg_left (show x^(p+1) ≤ x^p from pow_le_pow_of_le_one hx hy
      (by omega)) (mul_nonneg (Nat.cast_nonneg (p+1)) (sub_nonneg.mpr hy))
    rw [Nat.cast_add,Nat.cast_one] at h ⊢
    linarith only [h,ih, pow_succ x p]

lemma power_drop {p s : ℕ} (h : p ≤ s) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    p*(1-x^s) ≤ s*(1-x^p) := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih =>
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hy h)
      (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hy))
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [ih,hs,power_drop_base p hx hy]

lemma power_diff {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (s : ℕ) :
    (r^s)⁻¹-(t^s)⁻¹ = (1-(r/t)^s)*(r^s)⁻¹ := by
  rw [div_pow]
  field_simp

lemma power_remainder {p s d : ℕ} (hs : p+d=s) {r : ℝ} (hr : 0 < r) :
    r^d*(r^s)⁻¹ = (r^p)⁻¹ := by
  rw [← hs,pow_add]
  field_simp

lemma discount_step {p d s : ℕ} (hs : p+d=s) {K C r t : ℝ} (hc : 0 ≤ C)
    (hr : 0 < r) (hrt : r ≤ t) (hk : K ≤ C*r^d) :
    (p:ℝ)*K*((r^s)⁻¹-(t^s)⁻¹) ≤ s*C*((r^p)⁻¹-(t^p)⁻¹) := by
  have ht := hr.trans_le hrt
  have h0 : 0 ≤ r/t := by positivity
  have h1 := (div_le_one ht).mpr hrt
  rw [power_diff hr ht s,power_diff hr ht p]
  calc
    _ ≤ p*(C*r^d)*((1-(r/t)^s)*(r^s)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
        (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by positivity))
    _ = p*(1-(r/t)^s)*(C*(r^d*(r^s)⁻¹)) := by ring
    _ = p*(1-(r/t)^s)*(C*(r^p)⁻¹) := by rw [power_remainder hs hr]
    _ ≤ s*(1-(r/t)^p)*(C*(r^p)⁻¹) := mul_le_mul_of_nonneg_right
      (power_drop (by omega) h0 h1) (by positivity)
    _ = _ := by ring

lemma discount_sum {ι : Type*} {p d s : ℕ} (hs : p+d=s) {C : ℝ} (hc : 0 ≤ C)
    (f : ι → ℝ) (V : Finset ι) (K r : ℝ) (hr : 0 < r)
    (hf : ∀ x ∈ V, r ≤ f x)
    (hk : ∀ t : ℝ, r ≤ t → K + ((V.filter (fun x => f x ≤ t)).card:ℝ) ≤ C*t^d) :
    p*(K*(r^s)⁻¹ + ∑ x ∈ V, (f x^s)⁻¹) ≤ s*C*(r^p)⁻¹ := by
  classical
  induction V using Finset.strongInductionOn generalizing K r
  · rename_i V ih
    have hk0 : K ≤ C*r^d := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hk r le_rfl)
    by_cases hem : V.Nonempty
    · obtain ⟨x,hx,hmin⟩ := V.exists_min_image f hem
      have hnext : ∀ t : ℝ, f x ≤ t →
          K+1 + (((V.erase x).filter (fun y => f y ≤ t)).card:ℝ) ≤ C*t^d := by
        intro t ht
        have hm : x ∈ V.filter (fun y => f y ≤ t) := Finset.mem_filter.mpr ⟨hx,ht⟩
        have he := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_erase_add_one hm)
        rw [Finset.filter_erase,add_assoc,add_comm 1]
        rw [Nat.cast_add,Nat.cast_one] at he
        rw [he]
        exact hk t ((hf x hx).trans ht)
      have hi := ih (V.erase x) (Finset.erase_ssubset hx) (K+1) (f x) (hr.trans_le (hf x hx))
        (fun y hy => hmin y (Finset.mem_of_mem_erase hy)) hnext
      have hstep := discount_step hs hc hr (hf x hx) hk0
      rw [← V.add_sum_erase (fun y => (f y^s)⁻¹) hx]
      linarith only [hi,hstep]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty,add_zero]
      calc
        _ ≤ p*(C*r^d*(r^s)⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk0 (by positivity)) (Nat.cast_nonneg _)
        _ = p*C*(r^p)⁻¹ := by rw [mul_assoc C,power_remainder hs hr,mul_assoc]
        _ ≤ _ := by
          have hp : (p:ℝ) ≤ s := by exact_mod_cast (by omega : p ≤ s)
          gcongr

end Inhomogeneous
end
