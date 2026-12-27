import VSparse

/-! Canonical increasing matching on unchanged positions, and a finite
averaging bound for a sparse family. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

open Spacer Finset
variable {α : Type} [DecidableEq α] {x y : List α}

def changed (x y : List α) := univ.filter (fun i : Fin x.length => y[i.val]? ≠ x[i.val]?)

theorem same_positions (h : y.length = x.length) : x.length ≤ best x y + (changed x y).card := by
  let S := (changed x y)ᶜ
  let l := S.orderEmbOfFin rfl
  let r := l.trans (Fin.castOrderIso h.symm).toOrderEmbedding
  have M : Match x y S.card := by
    refine ⟨l,r,?_⟩
    intro i
    have hs : l i ∈ S := S.orderEmbOfFin_mem rfl i
    have he : y[(l i).val]? = x[(l i).val]? := by
      by_contra hn
      exact mem_compl.mp hs (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have hy : (l i).val < y.length := by rw [h]; exact (l i).isLt
    rw [List.getElem?_eq_getElem hy,List.getElem?_eq_getElem (l i).isLt] at he
    exact (Option.some.inj he).symm
  have hc : S.card + (changed x y).card = x.length := by
    rw [card_compl_add_card,Fintype.card_fin]
  exact hc.symm.le.trans (Nat.add_le_add_right (le_best M) _)

theorem fbar_upper (h : y.length = x.length) (hp : 0 < x.length) :
    fbar x y ≤ ((changed x y).card : ℝ) / x.length := by
  rw [fbar_eq (by omega),h]
  have he : (x.length : ℝ) ≤ (best x y : ℝ) + ((changed x y).card : ℝ) :=
    by exact_mod_cast same_positions h
  have hn : 0 < (x.length : ℝ) := by exact_mod_cast hp
  push_cast
  rw [← two_mul, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hn,one_mul]
  linarith

namespace Sparse
variable {m : ℕ} {f : Fin m → List α}

theorem total_changes (h : Sparse x f) : ∑ j, (changed x (f j)).card ≤ x.length := by
  have hx (i : Fin x.length) :
      (∑ j, if (f j)[i.val]? ≠ x[i.val]? then 1 else 0 : ℕ) ≤ 1 := by
    rw [sum_boole,Nat.cast_id]
    exact card_le_one.mpr fun j hj k hk => h.2 _ j k
      (mem_filter.mp hj).2 (mem_filter.mp hk).2
  calc
    _ = ∑ j, ∑ i : Fin x.length, if (f j)[i.val]? ≠ x[i.val]? then 1 else 0 := by
      simp only [changed,sum_boole,Nat.cast_id]
    _ ≤ ∑ _i : Fin x.length, 1 := by rw [sum_comm]; exact sum_le_sum fun i _ => hx i
    _ = _ := by simp

theorem small (h : Sparse x f) (hm : 0 < m) (hx : 0 < x.length) :
    ∃ j, fbar x (f j) ≤ 1 / (m : ℝ) := by
  have ht : ∃ j, m * (changed x (f j)).card ≤ x.length := by
    by_contra! hh
    have hs := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (show Nonempty (Fin m) from
      ⟨⟨0,hm⟩⟩)) (fun i _ => hh i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum] at hs
    exact hs.not_ge (Nat.mul_le_mul_left m h.total_changes)
  obtain ⟨j,hj⟩ := ht
  refine ⟨j,(fbar_upper (h.1 j) hx).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hj
end Sparse

end ToralAbC.Nested.Variable
