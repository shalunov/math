import IU1077NormalForcing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem transfers {M : Stage} (e : L.N ≤ M.N) {x : Seed} (f : IsOfFinOrder (L.π x)) :
    IsOfFinOrder (M.π x) := by
  obtain ⟨m,k,t⟩ := isOfFinOrder_iff_pow_eq_one.mp f
  rw [← map_pow] at t
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m,k,by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (e ((QuotientGroup.eq_one_iff _).mp t))⟩

theorem powers_finite (r : Reached L) {U S : Set Seed} (fu : U.Finite) (fs : S.Finite) :
    ∃ M : Stage, Reached M ∧ L.N ≤ M.N ∧ keeps L M S ∧ ∀ u ∈ U, IsOfFinOrder (M.π u) := by
  induction U,fu using Set.Finite.induction_on with
  | empty => exact ⟨L,r,le_rfl,fun _ _ _ _ k => k,by simp⟩
  | @insert x t _ _ ih =>
    obtain ⟨M,m,e,k,z⟩ := ih
    obtain ⟨N,g,b,l,p,_⟩ := power_request m x fs
    refine ⟨N,g,e.trans b,fun a ha c hc q => k _ ha _ hc (l a ha c hc q),?_⟩
    rintro u (rfl|w)
    · exact p
    exact transfers b (z u w)

theorem make_periodic (r : Reached L) {x : Seed} {S : Set Seed} (fs : S.Finite) :
    ∃ M : Stage, Reached M ∧ L.N ≤ M.N ∧ keeps L M S ∧
      TorsionLetters M ∧ IsOfFinOrder (M.π x) := by
  obtain ⟨M,m,e,k,z⟩ := powers_finite r (seedWords.finite.insert x) fs
  exact ⟨M,m,e,k,fun s => z _ (Set.mem_insert_of_mem _ s.property),z x (Set.mem_insert _ _)⟩

end
end IU1077.Cap.Filling
