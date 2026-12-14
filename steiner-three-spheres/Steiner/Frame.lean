module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

/-! Plane coordinates, metric contacts, and the matching lemma. -/

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 4

/-- A tetrahedron expressed in units of its inradius, with origin at the
incenter. Face i, opposite vertex i, has outward normal n i and support 1.
The last axiom says the four vertices affinely span the ambient space. -/
structure Frame where
  v : I → V
  n : I → V
  unit : ∀ i, ‖n i‖ = 1
  incident : ∀ {i j}, i ≠ j → ⟪n i, v j⟫ = 1
  inside : ∀ i, ⟪n i, v i⟫ < 1
  spans : ∀ x : V, ∃ w : I → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x

theorem fourth : ∀ i j k : I, ∃ l : I, l ≠ i ∧ l ≠ j ∧ l ≠ k := by decide

theorem covers : ∀ i j k l : I, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
    ∀ a : I, a = i ∨ a = j ∨ a = k ∨ a = l := by decide

namespace Frame
variable (T : Frame)
def A (i : I) := ‖T.v i‖
def c (i j : I) := ⟪T.v i, T.v j⟫
theorem c_sym (i j : I) : T.c i j = T.c j i := real_inner_comm _ _
theorem c_diag (i : I) : T.c i i = T.A i ^ 2 := real_inner_self_eq_norm_sq _

theorem n_ne {i j : I} (h : i ≠ j) : T.n i ≠ T.n j := by
  intro e
  have hh := T.incident h
  rw [e] at hh
  exact (T.inside j).ne hh

theorem v_ne {i j : I} (h : i ≠ j) : T.v i ≠ T.v j := by
  intro e
  have hh := T.incident h
  rw [← e] at hh
  exact (T.inside i).ne hh

theorem nn_lt {i j : I} (h : i ≠ j) : ⟪T.n i, T.n j⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (T.n_ne h)))
  rw [norm_sub_sq_real, T.unit, T.unit] at hp
  nlinarith

theorem A_gt (i : I) : 1 < T.A i := by
  obtain ⟨j, ji, _, _⟩ := fourth i i i
  obtain ⟨k, ki, kj, _⟩ := fourth i j j
  obtain ⟨l, li, hl⟩ : ∃ l : I, l ≠ i ∧ T.n l ≠ T.v i := by
    by_cases hn : T.n j = T.v i
    · exact ⟨k, ki, by rw [← hn]; exact T.n_ne kj⟩
    exact ⟨j, ji, hn⟩
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hl))
  rw [norm_sub_sq_real, T.unit, T.incident li] at hp
  unfold A
  nlinarith [norm_nonneg (T.v i)]

theorem bary {x : V} {w : I → ℝ}
    (hw : (∑ t, w t) = 1) (hx : (∑ t, w t • T.v t) = x) (i : I) :
    w i * (1 - ⟪T.n i, T.v i⟫) = 1 - ⟪T.n i, x⟫ := by
  calc
    _ = ∑ t, w t * (1 - ⟪T.n i, T.v t⟫) := by
      symm
      refine Finset.sum_eq_single i ?_ (by simp)
      intro t _ h
      rw [T.incident (Ne.symm h), sub_self, mul_zero]
    _ = _ := by
      rw [← hx, inner_sum]
      simp only [mul_sub, mul_one, real_inner_smul_right, Finset.sum_sub_distrib, hw]

/-- Even the larger exceptional relation cᵢⱼ ≥ 1 is a matching. -/
theorem matching {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hij : 1 ≤ T.c i j) : T.c i k < 1 := by
  by_contra! hik
  obtain ⟨l, li, lj, lk⟩ := fourth i j k
  obtain ⟨w, hw, hx⟩ := T.spans (T.n l)
  have hpos : ∀ t : I, t ≠ l → 0 < w t := by
    intro t tl
    have hm := T.bary hw hx t
    have hp := sub_pos.mpr (T.inside t)
    exact (mul_pos_iff_of_pos_right hp).mp (by rw [hm]; exact sub_pos.mpr (T.nn_lt tl))
  have hz : w l = 0 := by
    have hm := T.bary hw hx l
    rw [real_inner_self_eq_norm_sq, T.unit, one_pow, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (ne_of_gt (sub_pos.mpr (T.inside l)))
  have hp : 0 < ∑ t, w t * (T.c i t - 1) := by
    have hs : 1 < T.c i i := by rw [T.c_diag]; nlinarith [T.A_gt i]
    refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, mul_pos (hpos i li.symm) (sub_pos.mpr hs)⟩
    intro t _
    rcases covers i j k l ij ik jk li lj lk t with rfl | rfl | rfl | rfl
    · exact mul_nonneg (hpos _ li.symm).le (sub_nonneg.mpr hs.le)
    · exact mul_nonneg (hpos _ lj.symm).le (sub_nonneg.mpr hij)
    · exact mul_nonneg (hpos _ lk.symm).le (sub_nonneg.mpr hik)
    · simp [hz]
  have hn := T.incident li
  rw [real_inner_comm, ← hx, inner_sum] at hn
  simp only [real_inner_smul_right] at hn
  simp only [c, mul_sub, mul_one, Finset.sum_sub_distrib, hw, hn] at hp
  linarith

end Frame
end Steiner
