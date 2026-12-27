import DDGrid

/-! Diagonal coincidences are confined to two cell indices. Inexpensive
cells outside these exceptions still test both charts. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


def diagonal (H : ℕ) (J : ℤ) := Finset.univ.filter (fun c : Fin H =>
  2*(c.val:ℤ) = J%H ∨ 2*(c.val:ℤ) = J%H+H)

theorem diagonal_small (H : ℕ) (J : ℤ) : (diagonal H J).card ≤ 2 := by
  let F (v : ℤ) := Finset.univ.filter fun c : Fin H => 2*(c.val:ℤ) = v
  have hh (v) : (F v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    exact Fin.ext (by omega)
  have hs : diagonal H J ⊆ F (J%H) ∪ F (J%H+H) := by
    intro c hc
    simpa only [diagonal,F,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] using hc
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hh _) (hh _)))

theorem diagonal_mem {H : ℕ} (c : Fin H) (r J : ℤ)
    (he : J = 2*(c.val:ℤ) + r*H) : c ∈ diagonal H J := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [he,Int.add_mul_emod_self_right]
  by_cases ht : 2*(c.val:ℤ) < H
  · exact Or.inl (Int.emod_eq_of_lt (by omega) ht).symm
  right
  rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem scarce {H : ℕ} {v : ℝ} (hv : 0 < v) (hh : 48 ≤ H) (J : ℤ)
    (w : Fin H → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 24*∑ i, w i ≤ H*v) :
    ∃ F : Finset (Fin H), 6*F.card < H ∧ ∀ i, i ∉ F → i ∉ diagonal H J ∧ w i ≤ v := by
  let G := Finset.univ.filter fun i => v < w i
  have hg : (G.card:ℝ)*v ≤ ∑ i, w i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ G) (fun i _ _ => hw i))
    exact fun i hi => (Finset.mem_filter.mp hi).2.le
  have hn : 24*G.card ≤ H := by
    have ho : (24*(G.card:ℝ))*v ≤ H*v := by linarith
    exact_mod_cast le_of_mul_le_mul_right ho hv
  refine ⟨diagonal H J ∪ G,?_,?_⟩
  · have := Finset.card_union_le (diagonal H J) G
    have := diagonal_small H J
    omega
  intro i hi
  exact ⟨fun h => hi (Finset.mem_union_left _ h),
    le_of_not_gt fun h => hi (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩

end ToralAbC.Nested.Descent.Shift.Paired
