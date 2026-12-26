import IU923Base
import Mathlib.Topology.Baire.BaireMeasurable

/-! Exchange all but finitely many bits of a single row between two arrays.
A residual set can be thinned to one stable under every such exchange. -/

open Set Filter
open scoped Topology

namespace IU923

def swapRow (i : ℕ) (s : Finset ℕ) (p : W × W) : W × W :=
  (fun a b => if a = i ∧ b ∉ s then p.2 a b else p.1 a b,
   fun a b => if a = i ∧ b ∉ s then p.1 a b else p.2 a b)

theorem swapRow_involutive (i : ℕ) (s : Finset ℕ) : Function.Involutive (swapRow i s) := by
  intro p
  ext a b <;> by_cases h : a = i ∧ b ∉ s <;> simp [swapRow, h]

theorem continuous_swapRow (i : ℕ) (s : Finset ℕ) : Continuous (swapRow i s) := by
  unfold swapRow
  apply Continuous.prodMk
  · refine continuous_pi fun a => continuous_pi fun b => ?_
    by_cases h : a = i ∧ b ∉ s
    · simp only [ite_eq_left h]
      exact (continuous_apply_apply a b).comp continuous_snd
    · simp only [ite_eq_right h]
      exact (continuous_apply_apply a b).comp continuous_fst
  · refine continuous_pi fun a => continuous_pi fun b => ?_
    by_cases h : a = i ∧ b ∉ s
    · simp only [ite_eq_left h]
      exact (continuous_apply_apply a b).comp continuous_fst
    · simp only [ite_eq_right h]
      exact (continuous_apply_apply a b).comp continuous_snd

def swapRowHomeomorph (i : ℕ) (s : Finset ℕ) : W × W ≃ₜ W × W where
  toFun := swapRow i s
  invFun := swapRow i s
  left_inv := swapRow_involutive i s
  right_inv := swapRow_involutive i s
  continuous_toFun := continuous_swapRow i s
  continuous_invFun := continuous_swapRow i s

theorem swapRow_other (i : ℕ) (s : Finset ℕ) (p : W × W) (j : ℕ) (h : j ≠ i) :
    (swapRow i s p).1 j = p.1 j ∧ (swapRow i s p).2 j = p.2 j := by
  simp [swapRow, h]

theorem swapRow_same (i : ℕ) (s : Finset ℕ) (p : W × W) :
    {j | (swapRow i s p).1 i j ≠ p.2 i j}.Finite := by
  refine s.finite_toSet.subset fun j hj => ?_
  by_contra hn
  exact hj (ite_eq_left ⟨rfl, hn⟩)

theorem swapRow_F (i : ℕ) (s : Finset ℕ) (p : W × W) : F (swapRow i s p).2 p.2 := by
  refine (Set.finite_singleton i).subset fun j hj => ?_
  by_contra hn
  apply hj
  simp [(swapRow_other i s p j hn).2]

theorem swapRow_limit (i : ℕ) (p : W × W) :
    Tendsto (fun n => swapRow i (Finset.range n) p) atTop (𝓝 p) := by
  unfold swapRow
  refine Tendsto.prodMk_nhds ?_ ?_ <;>
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => tendsto_const_nhds.congr' ?_
  all_goals
    filter_upwards [eventually_gt_atTop b] with n hn
    simp [hn]

theorem swapRow_near {U : Set (W × W)} (hu : IsOpen U) {p : W × W} (hp : p ∈ U) (i : ℕ) :
    ∃ s, swapRow i s p ∈ U := by
  obtain ⟨n, hn⟩ := ((swapRow_limit i p).eventually (hu.eventually_mem hp)).exists
  exact ⟨Finset.range n, hn⟩

theorem swapRow_residual {G : Set (W × W)} (hg : G ∈ residual (W × W)) :
    ∃ H ∈ residual (W × W), H ⊆ G ∧ ∀ p ∈ H, ∀ i s, swapRow i s p ∈ H := by
  let step (p : W × W) (a : ℕ × Finset ℕ) := swapRow a.1 a.2 p
  let H := {p : W × W | ∀ l : List (ℕ × Finset ℕ), l.foldl step p ∈ G}
  refine ⟨H, ?_, fun _ hp => hp [], fun p hp i s l => hp ((i, s) :: l)⟩
  apply eventually_countable_forall.mpr
  intro l
  induction l with
  | nil => exact hg
  | cons a l ih =>
    exact (tendsto_residual_of_isOpenMap (continuous_swapRow a.1 a.2)
      (swapRowHomeomorph a.1 a.2).isOpenMap).eventually ih

end IU923
