module

public import Paper3.Occupation
public import Paper3.OverlapCount
public import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section
namespace Paper3.UnfrozenLower

/-- 0 and all the padded candidate positions for a family with ≤2 flips per site. -/
def calendar {n : ℕ} (path : Fin n → Loop) : Finset ℝ :=
  insert 0 (Finset.univ.image (fun ij : Fin n × Fin 2 => (path ij.1).2.2 ij.2.val))

theorem calendar_card {n : ℕ} (path : Fin n → Loop) :
    (calendar path).card ≤ 2*n+1 := by
  unfold calendar
  have h := Finset.card_image_le (s:=Finset.univ)
    (f:=fun ij : Fin n × Fin 2 => (path ij.1).2.2 ij.2.val)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
  exact (Finset.card_insert_le _ _).trans (by omega)

/-- Half-open jump convention: replace any t≥0 by the latest candidate ≤t.
Even simultaneous clocks remain on the correct side of every inequality. -/
theorem calendar_cover {n : ℕ} (path : Fin n → Loop)
    (htwo : ∀ i : Fin n, (path i).2.1 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s ∈ calendar path, 0 ≤ s ∧ s ≤ t ∧ state path s = state path t := by
  let e := (calendar path).filter (· ≤ t)
  have h0 : (0:ℝ) ∈ e := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ht⟩
  let s := e.max' ⟨0,h0⟩
  have hs : s ∈ e := Finset.max'_mem _ _
  have hst := (Finset.mem_filter.mp hs).2
  refine ⟨s,(Finset.mem_filter.mp hs).1,e.le_max' 0 h0,hst,?_⟩
  funext i
  change value (path i) s = value (path i) t
  have he :
      (∑ j ∈ Finset.range (2*(path i).2.1), if (path i).2.2 j ≤ s then (1:ℕ) else 0) =
      (∑ j ∈ Finset.range (2*(path i).2.1), if (path i).2.2 j ≤ t then (1:ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjl : j < 2*(path i).2.1 := Finset.mem_range.mp hj
    have hj2 : j < 2 := by have h := htwo i; omega
    have hm : (path i).2.2 j ∈ calendar path :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,⟨j,hj2⟩),Finset.mem_univ _,rfl⟩)
    by_cases h : (path i).2.2 j ≤ t
    · have h' : (path i).2.2 j ≤ s := e.le_max' _ (Finset.mem_filter.mpr ⟨hm,h⟩)
      simp [h,h']
    · have h' : ¬ ((path i).2.2 j ≤ s) := fun hs' => h (hs'.trans hst)
      simp [h,h']
  unfold value
  rw [he]

#print axioms calendar_card
#print axioms calendar_cover
end Paper3.UnfrozenLower
