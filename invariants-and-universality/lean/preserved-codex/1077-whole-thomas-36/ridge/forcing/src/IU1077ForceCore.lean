import IU1077ForceNormalized
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

include h
theorem solve_core {H : Subgroup Seed} (s : Letter)
    (ne : (H.map L.π).normalCore ≠ ⊥)
    {m : ℕ} (pos : 0 < m) (hm : (L.π s.val)^m ∈ H.map L.π) (R : ℕ) :
    ∃ a ∈ H, Eligible (identify L s a) ∧ keeps L (identify L s a) (seedWords.ball R) := by
  obtain ⟨inf,nc⟩ := normal_size h ne
  exact solve_normalized h (H.map L.π).normalCore_le inf nc s
    (by rw [normalizer_eq_top]; exact mem_top _) (m := m+m)
    (by omega) (by rw [pow_add]; exact mul_mem hm hm) R

theorem solve_finite_index {H : Subgroup Seed} [fi : (H.map L.π).FiniteIndex]
    (s : Letter) (R : ℕ) :
    ∃ a ∈ H, Eligible (identify L s a) ∧ keeps L (identify L s a) (seedWords.ball R) := by
  let K := (H.map L.π).normalCore
  have nz : K.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have ne : K ≠ ⊥ := by
    intro e
    have := h.infinite
    apply nz
    rw [e,Subgroup.index_bot,Nat.card_eq_zero_of_infinite]
  obtain ⟨m,l,_,g⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero (L.π s.val)
  exact solve_core h s ne l g R

theorem stop_index {H : Subgroup Seed} {s : Letter} {R : ℕ} (b : LetterStop L R H s) :
    (H.map L.π).index = 0 := by
  rw [← not_finiteIndex_iff]
  intro fi
  obtain ⟨a,ha,e⟩ := solve_finite_index h (H := H) s R
  exact b.2 a ha e

end
end IU1077.Cap.Filling
