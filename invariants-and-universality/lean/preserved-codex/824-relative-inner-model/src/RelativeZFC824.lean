import OrderType824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p : M.obj}
theorem inner_code (cp : code M p) : code (model h p) (parameter h cp.1) :=
  ((embedding h p).code_iff _).mp cp

/-- For a real p the class built in M from the predicate p is a
member-closed model of pure ZFC with precisely its own relative levels.
The well-order and every set restriction of it are internal. -/
theorem real_inner_zfc (rp : real M p) :
    let N := model h p
    let j := embedding h p
    let r := parameter h rp
    pureZFC N ∧ j.i r = p ∧ real N r ∧
    (∀ x, inside N r x) ∧
    (∀ t, (∃ x, j.i x = t) ↔ inside M p t) ∧
    (∀ x y, M.mem (j.i x) (j.i y) ↔ N.mem x y) ∧
    (∀ y t, M.mem t (j.i y) → ∃ x, j.i x = t) ∧
    (∀ a, M.Ordinal a → ∃ i, N.Ordinal i ∧ j.i i = a) ∧
    (∀ i X, N.Ordinal i → (level M p (j.i i) (j.i X) ↔ level N r i X)) ∧
    presents N r (precedes N r) precedesF ∧
    (∀ A, ∃ E, wellOrder N A E ∧ ∀ x y,
      N.atPair E x y ↔ N.mem x A ∧ N.mem y A ∧ precedes N r y x) ∧
    j.i N.omega = M.omega := by
  let j := embedding h p
  have a := reconstruct h rp
  refine ⟨⟨j.inside,relative_choice h rp⟩,rfl,parameter_real h rp,a,?_,j.mem,j.back,
    all_ordinals_old h p,fun _ X o => level_iff j (p := parameter h rp) (X := X) o,precedes_ok j.inside _,
    fun _ => well_order j.inside (fun x _ => a x),j.omega⟩
  intro t
  exact ⟨fun ⟨x,e⟩ => e ▸ belongs h p x,intro_obj h p⟩

/-- Specialization of the same-code rank and arithmetic transfer to
the actual inner structure with no model parameter to supply. -/
theorem relative_inner_zfc (cp : code M p) :
    let N := model h p
    let j := embedding h p
    let r := parameter h cp.1
    pureZFC N ∧ j.i r = p ∧ code N r ∧ (∀ x, inside N r x) ∧
    j.i N.omega = M.omega ∧
    (∀ a, M.Ordinal a → ∃ i, N.Ordinal i ∧ j.i i = a) ∧
    (∀ x y, real N x → real N y → (tle M (j.i x) (j.i y) ↔ tle N x y)) ∧
    (∀ q, real N q →
      ((¬ ∃ x, Tree.projection M (j.i q) x) ↔ ¬ ∃ x, Tree.projection N q x) ∧
      ((¬ ∃ x, Tree.projection N q x) → ∃ E G, Brief824.records N q E ∧ Brief824.records M (j.i q) (j.i E) ∧
        Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G))) ∧
    (∀ q, code M (j.i q) ↔ code N q) ∧
    (∀ x s, real N x → real N s → (I M p (j.i x) (j.i s) ↔ I N r x s)) ∧
    (∃ f, represented N r f ∧ ∀ g, represented N r g → g = f) ∧
    (∀ F, represented M p F → ∃ f, represented N r f ∧ ∀ x, real N x →
      M.app F (j.i x) = j.i (N.app f x) ∧
      ∀ s, real N s → (tle M (j.i s) (M.app F (j.i x)) ↔ tle N s (N.app f x))) := by
  have c := inner_code h cp
  obtain ⟨w,t,r,b,d⟩ := internal_transfer (embedding h p)
  exact ⟨(real_inner_zfc h cp.1).1,rfl,c,reconstruct h cp.1,w,all_ordinals_old h p,
    t,r,b,d _ c⟩
end Brief824.Relative
