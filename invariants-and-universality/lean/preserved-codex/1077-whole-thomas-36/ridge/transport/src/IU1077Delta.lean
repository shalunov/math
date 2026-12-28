import IU1077KazhdanSeedQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

open Cap Cap.Filling Graded
/-- The Kazhdan group required in the second citation. -/
theorem kazhdan_exists : KazhdanExists := by
  obtain ⟨N,n,h,s,q,k,_⟩ := kazhdan_seed_quotient
  exact ⟨Seed ⧸ N,inferInstance,h,s,q,k⟩

theorem after_delta :
    Printed ∨ (¬ MonsterExists ∧ ∀ P : Parameters, 3 ≤ P.d → 2 ≤ P.gaps → P.gaps < P.p.val →
      39 ≤ P.p.val → P.mixed_sphere ∨ P.mixed_disk ∨ P.long_pair) := by
  rcases ridge_alternative with h|⟨f,_⟩|h
  · exact .inl h
  · exact (f kazhdan_exists).elim
  exact .inr h

end
end IU1077
