import IU1077LetterRemainder
import IU1077ProperPair
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

open Cap Cap.Filling Graded Alphabet

/-- Residual obstructions after power filling, normal generation
and the graded rank-one cancellation argument. -/
theorem ridge_alternative :
    Printed ∨
    (¬ KazhdanExists ∧ TwoStop ∧
      ∀ R : ℕ, ∃ M : Stage, keeps origin M (seedWords.ball R) ∧
        Infinite M.Q ∧ IsSimpleGroup M.Q ∧ icc M.Q ∧ Kazhdan M.Q ∧
        (∀ x : M.Q, IsOfFinOrder x) ∧ (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧
        PrimeFinite M ∧ ProperPair M) ∨
    (¬ MonsterExists ∧ ∀ P : Parameters, 3 ≤ P.d → 2 ≤ P.gaps → P.gaps < P.p.val →
      39 ≤ P.p.val → P.mixed_sphere ∨ P.mixed_disk ∨ P.long_pair) := by
  rcases ascent_alternative with done|⟨f,_⟩|⟨f,_⟩
  · exact .inl done
  · exact .inr (.inl ⟨f,two_failure f,simple_gap f⟩)
  refine .inr (.inr ⟨f,?_⟩)
  intro P hd hg hp hl
  rcases P.graded_remainder hd hg hp hl with a|b|c|⟨j,m⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c)
  exact (f ⟨_,_,_,j,m⟩).elim

end
end IU1077
