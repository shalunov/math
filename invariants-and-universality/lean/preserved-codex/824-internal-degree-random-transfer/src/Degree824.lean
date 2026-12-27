import FunctionDegree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
theorem ordinary_payoff {r : M.obj} (b : Borel h r) :
    ∃ p, code M p ∧ (∀ x s, real M x → real M s →
      (Ordinary.test h r x s ↔ I M p x s)) ∧ relativeStep M p := by
  obtain ⟨p,c,e⟩ := compile h (stored_decode h b.1.1) b.1.2
  exact ⟨p,c,fun _ _ rx rs => (e _ _ rx rs).2 (zero h),relative_payoff h c⟩

/-- Partial result for the coded Borel corollary. Both transfers are
same-code results. No winning-name existence or selection is inferred. -/
theorem degree_random_transfer :
    ∀ D : Sets.{u}, ∀ z : ZF D,
      (∀ p, code D p → relativeStep D p) ∧
      (∀ r, Borel z r → ∃ p, code D p ∧
        (∀ x s, real D x → real D s → (Ordinary.test z r x s ↔ I D p x s)) ∧ relativeStep D p) ∧
      (∀ p f, represented D p f → functionStep D p f) ∧
      (∀ f, Word.allBasic z f → ∃ p, code D p ∧ represented D p f ∧ functionStep D p f) ∧
      (∀ p Q V, classes D p Q V → choice D →
        ∃ a b, condition D a ∧ code D b ∧
          (∀ x, real D x → event D a x ∧ ¬event D b x) ∧ D.app V a ≠ D.app V b) ∧
      (∀ U, smallOpen D U D.one → ∃ x, real D x ∧ ¬openCover D U x) :=
  fun _ z => ⟨fun _ => relative_payoff z,fun _ => ordinary_payoff z,
    fun _ _ => function_step z,fun _ => all_basic_step z,
    fun _ _ _ t a => nontrivial z a t,fun _ => half_avoided z⟩
end Brief824.Degree
