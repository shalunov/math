module

public import Split
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K]

lemma roots_two {a b : K} (ha : a^2=1) (hb : b^2=1) (hne : a ≠ b) : 1+b*a=0 := by
  have h : (a-b)*(1+b*a)=0 := by linear_combination b*ha - a*hb
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

lemma roots_three {a b : K} (ha : a^3=1) (hb : b^3=1) (hne : a ≠ b) :
    1+b^2*a+b*a^2=0 := by
  have h : (a-b)*(1+b^2*a+b*a^2)=0 := by linear_combination b*ha - a*hb
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

lemma roots_three_all {a b : K} (ha : a^3=1) (hb : b^3=1) (hb' : b ≠ 1) :
    a = 1 ∨ a = b ∨ a = b^2 := by
  have hh : 1+b^2+b = 0 := by simpa using roots_three (by simp : (1:K)^3=1) hb hb'.symm
  suffices (a-1)*((a-b)*(a-b^2))=0 by simpa only [mul_eq_zero,sub_eq_zero] using this
  linear_combination ha + (a-1)*hb - a*(a-1)*hh

lemma roots_three_sq {b : K} (hb : b^3=1) (hb' : b ≠ 1) : b^2 ≠ b := by
  intro h
  have he : b^3 = b := by rw [pow_succ, h, ← pow_two, h]
  exact hb' (he.symm.trans hb)

def fibre (χ : ι → K) (z : K) : Finset ι := univ.filter (fun i => χ i = z)
@[simp] lemma mem_fibre (χ : ι → K) (z : K) (i : ι) : i ∈ fibre χ z ↔ χ i = z := by simp [fibre]

namespace Spectrum
variable (E : Spectrum ι K V)

lemma test_fibre (χ : ι → K) (z : K) (i : ι) (x : V) :
    E.atom i (E.proj (fibre χ z) x) = if χ i = z then E.atom i x else 0 := by
  simp only [E.test,mem_fibre]

def Diagonal (U : V ≃ₗ[K] V) (χ : ι → K) : Prop := ∀ i x, E.atom i (U x) = χ i • E.atom i x

lemma upper_two (U : V ≃ₗ[K] V) (χ : ι → K) (hu : E.Diagonal U χ)
    (hc : ∀ i, χ i ^ 2 = 1) (hp : (2:K) ≠ 0) (z : K) (hz : z ^ 2 = 1) :
    E.cut S (fibre χ z) ≤ 2 * loss S U.toLinearMap := by
  have h : loss S (E.proj (fibre χ z)) ≤ loss S U.toLinearMap + loss S U.toLinearMap := by
    apply loss_bound
    intro x hx hy _
    have eq : (2:K) • E.proj (fibre χ z) x = x + z • U x := by
      apply E.determine; intro i
      rw [map_smul, E.test_fibre, map_add, map_smul, hu, smul_smul]
      by_cases hi : χ i = z
      · rw [if_pos hi, hi, ← pow_two, hz, one_smul, two_smul]
      · have he (a : K) (y : V) : y + a • y = (1+a) • y := by rw [add_smul,one_smul]
        rw [if_neg hi, smul_zero, he, roots_two (hc i) hz hi, zero_smul]
    have hh := S.smul_mem (2:K)⁻¹ (show (2:K) • E.proj (fibre χ z) x ∈ S by
        rw [eq]; exact S.add_mem hx (S.smul_mem z hy))
    rwa [inv_smul_smul₀ hp] at hh
  unfold cut; linarith

lemma upper_three (U : V ≃ₗ[K] V) (χ : ι → K) (hu : E.Diagonal U χ)
    (hc : ∀ i, χ i ^ 3 = 1) (hp : (3:K) ≠ 0) (z : K) (hz : z ^ 3 = 1) :
    E.cut S (fibre χ z) ≤ 2 * loss S U.toLinearMap := by
  have h : loss S (E.proj (fibre χ z)) ≤ loss S U.toLinearMap + loss S U.symm.toLinearMap := by
    apply loss_bound
    intro x hx hy hw
    have eq : (3:K) • E.proj (fibre χ z) x = x + z^2 • U x + z • U.symm x := by
      apply E.determine; intro i
      have hsym : E.atom i (U.symm x) = χ i ^ 2 • E.atom i x := by
        conv_rhs => rw [← U.apply_symm_apply x,hu, smul_smul, ← pow_succ, hc, one_smul]
      rw [map_smul, E.test_fibre, map_add, map_add, map_smul, hu, map_smul, hsym,
          smul_smul, smul_smul]
      have h₁ (a b : K) (y : V) : y + a • y + b • y = (1+a+b) • y := by
        rw [add_smul,add_smul,one_smul]
      rw [h₁]
      by_cases hi : χ i = z
      · rw [if_pos hi, hi, ← pow_succ, mul_comm z, ← pow_succ, hz]
        norm_num
      · rw [if_neg hi, smul_zero, roots_three (hc i) hz hi, zero_smul]
    have hh := S.smul_mem (3:K)⁻¹ (show (3:K) • E.proj (fibre χ z) x ∈ S by
        rw [eq]; exact S.add_mem (S.add_mem hx (S.smul_mem _ hy)) (S.smul_mem z hw))
    rwa [inv_smul_smul₀ hp] at hh
  rw [loss_symm] at h
  unfold cut; linarith

end Spectrum
end Spectral
