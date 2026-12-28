import IU1077StageLetter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem no_force_stop (r : Reached L) (n : ℕ) (H : Subgroup Seed) :
    ¬ ForceStop L n H := by
  intro stop
  obtain ⟨ls,_,inf,nc,_⟩ := forcing_domain r stop
  obtain ⟨M,_,g,_,i,j,k,s,_,st⟩ := letter_failure r.ready ls inf nc stop
  obtain ⟨y,hy,_,q,e,_⟩ := stage_letter g i j s k
  exact st.2 y hy ⟨e,q⟩

theorem all_stages : ¬ Stops := by
  rintro ⟨L,r,n,⟨g,z⟩|⟨H,z⟩⟩
  · exact no_power_stop r.ready n g z
  exact no_force_stop r n H z

/-- Both kinds of finite requests can be met. Apply the original protected
tower on the actual Caprace kernel. -/
theorem kazhdan_seed_quotient :
    ∃ N : Subgroup Seed, ∃ _hn : N.Normal,
      Infinite (Seed ⧸ N) ∧ IsSimpleGroup (Seed ⧸ N) ∧ QuasiFinite (Seed ⧸ N) ∧
      Kazhdan (Seed ⧸ N) ∧ icc (Seed ⧸ N) ∧
      (∀ K : Subgroup (Seed ⧸ N), Finite K → Nat.card K = 1 ∨ Nat.Prime (Nat.card K)) :=
  filling_alternative.resolve_left all_stages

end
end IU1077.Cap.Filling
