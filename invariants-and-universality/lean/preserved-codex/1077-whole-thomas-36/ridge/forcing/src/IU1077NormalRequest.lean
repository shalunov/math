import IU1077NormalReach
import IU1077FinitePeriod
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def Full (M : Stage) (x : Seed) : Prop :=
  M.π x = 1 ∨ normalClosure ({M.π x} : Set M.Q) = ⊤

theorem normal_request (r : Reached L) (x : Seed) {S : Set Seed} (fs : S.Finite) :
    ∃ M : Stage, Reached M ∧ L.N ≤ M.N ∧ keeps L M S ∧
      IsOfFinOrder (M.π x) ∧ Full M x := by
  obtain ⟨A,m,e,k,z,t⟩ := make_periodic (x := x) r fs
  by_cases ne : A.π x = 1
  · exact ⟨A,m,e,k,t,.inl ne⟩
  obtain ⟨a,g,j⟩ := force_wrapped m.ready m.listed z ne fs
  have nz : normalClosure ({A.π x} : Set A.Q) ≠ ⊥ := fun v =>
    ne (mem_bot.mp (v ▸ (subset_normalClosure (Set.mem_singleton (A.π x)))))
  obtain ⟨inf,nc⟩ := normal_size m.ready nz
  rw [← wrapped_image] at inf nc
  have q := finite_reached m a nc inf g
  have b : A.N ≤ (force A (wrapped A x) a).N := A.le_add _
  exact ⟨_,q,e.trans b,fun _ hu _ hv w => k _ hu _ hv (j _ hu _ hv w),
    transfers b t,.inr (normally_generates x a)⟩

end
end IU1077.Cap.Filling
