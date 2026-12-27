import IU1077ChamberHeight
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray

theorem high_ab {g : E} {i j : Slot}
    (hi : hb (flip g i) ≤ min (ha g) (hb g)) (hj : hb (flip g j) ≤ min (ha g) (hb g)) :
    i = j := by
  rcases le_total (hb g) (ha g) with h|h
  · have he := common_max (show Measured (atA g) from measured .a g) (Turn.aa g i).adj (Turn.aa g j).adj
      (by rw [toB]; exact h)
      (by rw [toB,← same_a g i,toB]; exact le_min_iff.mp hi |>.2)
      (by rw [toB,← same_a g j,toB]; exact le_min_iff.mp hj |>.2)
    exact flip_inj (ab.inj he)
  have he := common_max (show Measured (atB g) from measured .b g) (Turn.bc g i).adj (Turn.bc g j).adj
    (by rw [toA]; exact h)
    (by rw [toA,toOther]; exact le_min_iff.mp hi |>.1)
    (by rw [toA,toOther]; exact le_min_iff.mp hj |>.1)
  exact (bb.inj he).1

theorem high_bc_aux {g h : E} {i : Slot} (he : tag i g = tag i h)
    (h₀ : hb (flip g i) ≤ hb g) (hg : ha g ≤ hb (flip g i))
    (hh : ha h ≤ hb (flip h i)) : g = h := by
  have hc : Adj (bb i (tag i g)) (ba h) := by rw [he]; exact (Turn.cb h i).adj
  have ht := common_max (show Measured (atB g) from measured .b g) (Turn.cb g i).adj hc
    (by rw [toOther]; exact h₀)
    (by rw [toOther,toA]; exact hg)
    (by rw [toOther,same_b he,toA,same_b (flip_tag he)]; exact hh)
  exact ba.inj ht

theorem high_bc {g h : E} {i : Slot} (he : tag i g = tag i h)
    (hg : ha g ≤ min (hb g) (hb (flip g i)))
    (hh : ha h ≤ min (hb h) (hb (flip h i))) : g = h := by
  rcases le_total (hb (flip g i)) (hb g) with h₀|h₀
  · exact high_bc_aux he h₀ (le_min_iff.mp hg).2 (le_min_iff.mp hh).2
  have ht := high_bc_aux (flip_tag he) (by rw [twice]; exact h₀)
    (by rw [twice,ha,same_a]; exact (le_min_iff.mp hg).1)
    (by rw [twice,ha,same_a]; exact (le_min_iff.mp hh).1)
  simpa only [twice] using congrArg (fun u => flip u i) ht

abbrev Tiles := Finset (E × Slot)
inductive Leaf (F : Tiles) (g : E) (i : Slot) : Prop
  | ac : (flip g i,i) ∉ F → Leaf F g i
  | ab : (∀ j, (g,j) ∈ F → i = j) → Leaf F g i
  | bc : (∀ h, (h,i) ∈ F → tag i g = tag i h → g = h) → Leaf F g i

def score (p : E × Slot) :=
  max (ha p.1 + hb p.1) (hb p.1 + hb (flip p.1 p.2))

/-- Every finite nonempty set of original triangles contains a
triangle with a free edge. If ac always occurs in pairs, choose a
paired edge maximizing the sum of the heights of its endpoints. -/
theorem free_panel {F : Tiles} (h : F.Nonempty) :
    ∃ g i, (g,i) ∈ F ∧ Leaf F g i := by
  by_cases hu : ∀ p ∈ F, (flip p.1 p.2,p.2) ∈ F
  · obtain ⟨⟨g,i⟩,hi,hm⟩ := Finset.exists_max_image F score h
    have bound (u j) (hj : (u,j) ∈ F) :
        ha u + hb u ≤ score (g,i) ∧ hb u + hb (flip u j) ≤ score (g,i) ∧
        ha u + hb (flip u j) ≤ score (g,i) := by
      obtain ⟨hs,ht⟩ := max_le_iff.mp (hm (u,j) hj)
      have hw : ha (flip u j) + hb (flip u j) ≤ score (g,i) :=
        (max_le_iff.mp (hm _ (hu _ hj))).1
      rw [ha,same_a] at hw
      exact ⟨hs,ht,hw⟩
    refine ⟨g,i,hi,?_⟩
    rcases le_total (hb g + hb (flip g i)) (ha g + hb g) with h₁|h₁
    · have he : score (g,i) = ha g + hb g := max_eq_left h₁
      have hh (j) (hj : (g,j) ∈ F) : hb (flip g j) ≤ min (ha g) (hb g) := by
        obtain ⟨_,h₂,h₃⟩ := bound _ _ hj
        omega
      exact .ab (fun _ hj => high_ab (hh _ hi) (hh _ hj))
    have he : score (g,i) = hb g + hb (flip g i) := max_eq_right h₁
    have hh (u) (hj : (u,i) ∈ F) (ht : tag i g = tag i u) :
        ha u ≤ min (hb u) (hb (flip u i)) := by
      obtain ⟨h₂,_,h₃⟩ := bound _ _ hj
      have e₁ : hb g = hb u := congrArg height (same_b ht)
      have e₂ : hb (flip g i) = hb (flip u i) := congrArg height (same_b (flip_tag ht))
      omega
    exact .bc (fun u hj ht => high_bc ht (hh _ hi rfl) (hh u hj ht))
  push Not at hu
  obtain ⟨⟨g,i⟩,hi,hn⟩ := hu
  exact ⟨g,i,hi,.ac hn⟩
end Straight

end
end IU1077.Cap.Development
