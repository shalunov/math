module

public import Minkowski50.Torus

@[expose] public section

open Finset Real
open scoped RealInnerProductSpace
namespace Inhomogeneous
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pairEnergy (S : Finset ι) (f : ι → E) :
    ∑ i ∈ S, ∑ j ∈ S, dist (f i) (f j)^2 =
      2*(S.card:ℝ)*(∑ i ∈ S, ‖f i‖^2) - 2*‖∑ i ∈ S, f i‖^2 := by
  simp_rw [dist_eq_norm,norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
  ring

lemma pairPacking (S : Finset ι) (f : ι → E) (x : E) (ρ : ℝ) (hp : 0 < ρ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ dist (f i) (f j) ^ 2) :
    (∑ i ∈ S, (ρ - 2*dist x (f i)^2)) ≤ ρ := by
  classical
  by_cases hS : S.Nonempty
  · let g := fun i => x - f i
    have h1 : (S.card:ℝ)*((S.card:ℝ)*ρ-ρ) ≤ ∑ i ∈ S, ∑ j ∈ S, dist (g i) (g j)^2 := by
      calc
        _ = ∑ _i ∈ S, ((S.card:ℝ)*ρ-ρ) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := by
          refine sum_le_sum (fun i hi => ?_)
          calc
            _ = ∑ j ∈ S, (ρ - if i = j then ρ else 0) := by
              rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hi]
            _ ≤ _ := by
              refine sum_le_sum (fun j hj => ?_)
              by_cases he : i = j
              · simp [he]
              · rw [if_neg he,sub_zero]
                have hh := h i hi j hj he
                rw [dist_eq_norm] at hh ⊢
                rw [show g i-g j = f j-f i by unfold g; abel,norm_sub_rev]
                exact hh
    rw [pairEnergy] at h1
    have hpS : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
    apply (mul_le_mul_iff_right₀ hpS).mp
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    simp only [dist_eq_norm]
    change _ * (_ * ρ - 2 * ∑ i ∈ S, ‖g i‖ ^ 2) ≤ _
    nlinarith only [h1,sq_nonneg ‖∑ i ∈ S, g i‖]
  · simpa [not_nonempty_iff_eq_empty.mp hS] using hp.le

lemma packing (S : Finset ι) (f : ι → E) (x : E) (ρ : ℝ) (hp : 0 < ρ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ dist (f i) (f j) ^ 2) :
    (∑ i ∈ S, max (ρ - 2*dist x (f i)^2) 0) ≤ ρ := by
  classical
  let p := fun i => 0 ≤ ρ - 2*dist x (f i)^2
  have hs := pairPacking (S.filter p) f x ρ hp
    (fun i hi j hj => h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  rw [sum_filter] at hs
  convert hs using 1
  exact sum_congr rfl (fun i _ => by simp [max_def]; split <;> split <;> linarith)

end Inhomogeneous
