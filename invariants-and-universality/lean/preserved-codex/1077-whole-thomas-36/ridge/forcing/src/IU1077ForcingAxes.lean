import IU1077TorsionBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem inf_image {H : Subgroup Seed} (a b : Seed) (ha : a ∈ H) (hb : b ∈ H)
    (t : ¬ Commute (L.π b) (L.π a)) (he : Eligible L) :
    Infinite (H.map L.π) ∧ ¬ IsCyclic (H.map L.π) := by
  have nc : ¬ IsCyclic (H.map L.π) := by
    intro cyc
    have z := IsCyclic.isMulCommutative (α := H.map L.π)
    exact t (congrArg Subtype.val (z.is_comm.comm
      (⟨L.π b,mem_map_of_mem _ hb⟩ : H.map L.π) ⟨L.π a,mem_map_of_mem _ ha⟩))
  refine ⟨⟨?_⟩,nc⟩
  intro hf
  rcases he.finite_control _ hf with v|v
  · have := (Nat.card_eq_one_iff_unique.mp v).1
    exact nc ⟨1,fun x => ⟨0,Subsingleton.elim _ _⟩⟩
  have : Fact (Nat.card (H.map L.π)).Prime := ⟨v⟩
  exact nc (isCyclic_of_prime_card rfl)

include h in
theorem subgroup_axes {H : Subgroup Seed} (inf : Infinite (H.map L.π))
    (nc : ¬ IsCyclic (H.map L.π)) :
    ∃ a ∈ H, ∃ b ∈ H, ¬ IsOfFinOrder (L.π a) ∧ ¬ Commute (L.π b) (L.π a) ∧
      ∀ i j : ℤ, i ≠ 0 → MulAut.conj (L.π b) ((L.π a)^i) ≠ (L.π a)^j := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨_,⟨a,ha,rfl⟩,t⟩ := (metric L).infinite_member hh inf
  have ne : ¬ H.map L.π ≤ axisGroup (L.π a) := by
    have := axis_cyclic h t
    exact fun incl => nc (Subgroup.isCyclic_of_le incl)
  obtain ⟨_,⟨b,hb,rfl⟩,n⟩ := Set.not_subset.mp
    (show ¬ (H.map L.π : Set L.Q) ⊆ axisGroup (L.π a) from ne)
  refine ⟨a,ha,b,hb,t,fun c => n (mem_centralizer_singleton_iff.mpr c),?_⟩
  intro i j ni eq
  apply n
  apply no_cross h t (zpow_mem (along (L.π a)).property i)
  · exact fun e => t (isOfFinOrder_iff_zpow_eq_one.mpr ⟨_,ni,e⟩)
  change MulAut.conj (L.π b) ((L.π a)^i) ∈ axisGroup (L.π a)
  rw [eq]
  exact zpow_mem (along (L.π a)).property j

end
end IU1077.Cap.Filling
