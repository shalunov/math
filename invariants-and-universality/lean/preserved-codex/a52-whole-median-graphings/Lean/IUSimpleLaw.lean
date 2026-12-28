import IUNormalRows

/-!
For finite rows the one-sided set test gives an ℓ¹ bound with
factor two. This also verifies the u-amenability conclusion for
the finite edge-label proposition independently of median geometry.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

namespace SimpleRows
variable {R : ℕ} {ε : ℝ} (A : SimpleRows G R ε)

def entry (x z : X) : ℝ := if z ∈ A.bag x then A.wt x z else 0

theorem off {x z : X} (a : z ∉ A.bag x) : A.entry x z = 0 := ite_eq_right a

theorem total (x : X) {s : Finset X} (h : A.bag x ⊆ s) :
    ∑ z ∈ s, A.entry x z = 1 := by
  rw [← sum_subset h (f:=A.entry x) (fun z _ hz => A.off hz)]
  exact (sum_congr rfl (fun _ hz => ite_eq_left hz)).trans (A.prob x)

theorem test (x : X) {s : Finset X} (h : A.bag x ⊆ s) (U : Set X) :
    ∑ z ∈ s, (if z ∈ U then A.entry x z else 0) = mass (A.bag x) (A.wt x) U := by
  rw [← sum_subset h (f:=fun z => if z ∈ U then A.entry x z else 0)
    (fun z _ hz => by simp [A.off hz])]
  exact sum_congr rfl (fun z hz => by simp [entry,hz])

theorem law : Law G R (2*ε) A.entry := by
  refine ⟨Measurable.ite A.mb A.mw measurable_const,?_,?_,?_,?_⟩
  · intro x z
    unfold entry
    split
    · exact A.pos _ _ (by assumption)
    · exact le_rfl
  · exact fun _ _ a => A.off (fun h => a (A.reach _ _ h))
  · intro x
    rw [← A.total x (Subset.refl _)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hz => A.off hz)
  intro x y e
  let s := A.bag x ∪ A.bag y
  have sx : A.bag x ⊆ s := subset_union_left
  have sy : A.bag y ⊆ s := subset_union_right
  let U := {z | A.entry y z ≤ A.entry x z}
  have elem (z : X) : |A.entry x z - A.entry y z| =
      2 * ((if z ∈ U then A.entry x z else 0) - (if z ∈ U then A.entry y z else 0)) -
        (A.entry x z - A.entry y z) := by
    by_cases h : A.entry y z ≤ A.entry x z
    · simp only [U, Set.mem_ofPred_eq,ite_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · simp only [U, Set.mem_ofPred_eq,ite_eq_right h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring
  rw [finite_l1 (S:=s) (fun _ hn => A.off (fun h => hn (sx h)))
    (fun _ hn => A.off (fun h => hn (sy h)))]
  simp_rw [elem]
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,A.total _ sx,A.total _ sy,
    A.test _ sx U,A.test _ sy U,sub_self, sub_zero]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A.near _ _ e U)) (by norm_num)

end SimpleRows
end IUMedian
