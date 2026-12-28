import IU1077ForcePartial
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def LetterStop (M : Stage) (R : ℕ) (H : Subgroup Seed) (s : Letter) :=
  M.π s.val ∉ H.map M.π ∧ ∀ a ∈ H,
    ¬ (Eligible (identify M s a) ∧ keeps M (identify M s a) (seedWords.ball R))

theorem stop_or_solve (M : Stage) (t : Eligible M) (R : ℕ) (H : Subgroup Seed) (s : Letter) :
    LetterStop M R H s ∨ ∃ a : H,
      Eligible (identify M s a.val) ∧ keeps M (identify M s a.val) (seedWords.ball R) := by
  by_cases sol : ∃ a : H,
      Eligible (identify M s a.val) ∧ keeps M (identify M s a.val) (seedWords.ball R)
  · exact .inr sol
  refine .inl ⟨?_,fun a ha z => sol ⟨⟨a,ha⟩,z⟩⟩
  rintro ⟨a,ha,e⟩
  apply sol
  refine ⟨⟨a,ha⟩,?_⟩
  have k : identify M s a = M := add_killed _ (by rw [e,mul_inv_cancel])
  rw [k]
  exact ⟨t,fun _ _ _ _ h => h⟩

def Solved (L M : Stage) (R : ℕ) :=
  Listed M ∧ Eligible M ∧ keeps L M (seedWords.ball R)

include h in
theorem finite_letters (l : Listed L) (R : ℕ) (H : Subgroup Seed) (F : Finset Letter) :
    (∃ (M : Stage) (s : Letter), Solved L M R ∧ LetterStop M R H s) ∨
      (∃ a : Letter → H, Solved L (assigned L H a F) R) := by
  induction F using Finset.induction_on with
  | empty =>
    right
    refine ⟨fun _ => 1,?_⟩
    rw [assigned_empty]
    exact ⟨l,h,fun _ _ _ _ t => t⟩
  | @insert s F hs ih =>
    rcases ih with t|⟨u,m⟩
    · exact .inl t
    rcases stop_or_solve _ m.2.1 R H s with bad|⟨a,g,k⟩
    · exact .inl ⟨_,s,m,bad⟩
    right
    refine ⟨Function.update u s a,?_⟩
    rw [assign_more u hs]
    exact ⟨add_finite m.1 _ (Set.finite_singleton _),g,
      fun x hx y hy e => m.2.2 _ hx _ hy (k x hx y hy e)⟩

end
end IU1077.Cap.Filling
