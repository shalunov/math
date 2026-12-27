import Substructure824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable (p : M.obj)
theorem internal_sep (f : Formula) (s : Nat → (model h p).obj) (A : (model h p).obj) :
    ∃ B, ∀ x, (model h p).mem x B ↔
      (model h p).mem x A ∧ f.holds (model h p).mem (push x s) := by
  obtain ⟨B,m,t⟩ := class_separation h f (fun i => incl h p (s i))
    (fun i => belongs h p (s i)) (belongs h p A)
  obtain ⟨b,rfl⟩ := intro_obj h p m
  exact ⟨b,fun x => (t _).trans (and_congr Iff.rfl (one_holds h p s f x).symm)⟩

theorem internal_repl (f : Formula) (s : Nat → (model h p).obj) (A : (model h p).obj)
    (g : ∀ x, (model h p).mem x A → ∃ y, f.holds (model h p).mem (push y (push x s)) ∧
      ∀ z, f.holds (model h p).mem (push z (push x s)) → z = y) :
    ∃ B, ∀ y, (model h p).mem y B ↔
      ∃ x, (model h p).mem x A ∧ f.holds (model h p).mem (push y (push x s)) := by
  obtain ⟨B,m,t⟩ := class_replacement h f (fun i => incl h p (s i))
      (fun i => belongs h p (s i)) (belongs h p A) (by
    intro x u
    obtain ⟨x,rfl⟩ := all_members h p u
    obtain ⟨y,e,k⟩ := g x u
    refine ⟨_,belongs h p y,(two_holds h p s f x y).mp e,?_⟩
    intro z b v
    obtain ⟨z,rfl⟩ := intro_obj h p b
    exact congrArg _ (k z ((two_holds h p s f x z).mpr v)))
  obtain ⟨b,rfl⟩ := intro_obj h p m
  refine ⟨b,?_⟩
  intro y
  refine (t (incl h p y)).trans ?_
  constructor
  · rintro ⟨_,x,u,v⟩
    obtain ⟨x,rfl⟩ := all_members h p u
    exact ⟨x,u,(two_holds h p s f x y).mpr v⟩
  · exact fun ⟨x,u,v⟩ => ⟨belongs h p y,_,u,(two_holds h p s f x y).mp v⟩

theorem internal_app (f x y : (model h p).obj) (m : (model h p).atPair f x y)
    (e : ∀ z, (model h p).atPair f x z → z = y) : (model h p).app f x = y := by
  have q : M.app (incl h p f) (incl h p x) = incl h p y := by
    apply h.application _ _ _ m
    intro z v
    have r : inside M p z := member_closed h (unions h (unions h (belongs h p f))) (h.bound v)
    obtain ⟨z,rfl⟩ := intro_obj h p r
    exact congrArg _ (e z v)
  change innerApp h p (M.app (incl h p f) (incl h p x)) = y
  rw [q]
  apply incl_inj h p
  simp only [innerApp,dite_eq_left (belongs h p y)]
  rfl

theorem inner_zf : ZF (model h p) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,internal_sep h p,internal_repl h p,internal_app h p⟩
  · intro a b e
    apply incl_inj h p
    apply h.ext
    intro t
    constructor
    · intro u
      obtain ⟨x,rfl⟩ := all_members h p u
      exact (e x).mp u
    · intro u
      obtain ⟨x,rfl⟩ := all_members h p u
      exact (e x).mpr u
  · exact fun x => h.empty_spec (incl h p x)
  · intro a b x
    exact (h.pair_spec (incl h p a) (incl h p b) (incl h p x)).trans
      (or_congr (incl_eq h p x a) (incl_eq h p x b))
  · intro a x
    refine (h.union_spec (incl h p a) (incl h p x)).trans ?_
    constructor
    · rintro ⟨t,u,v⟩
      obtain ⟨b,rfl⟩ := all_members h p u
      exact ⟨b,u,v⟩
    · exact fun ⟨b,u,v⟩ => ⟨incl h p b,u,v⟩
  · intro a x
    exact ((Classical.choose_spec (inner_power h (belongs h p a))).2 (incl h p x)).trans
      ⟨fun v => (sub_iff h p x a).mpr v.2,fun e => ⟨belongs h p x,(sub_iff h p x a).mp e⟩⟩
  · refine ⟨⟨h.zero_nat,fun x u => h.succ_nat (x := incl h p x) u⟩,?_⟩
    intro a ind
    apply (sub_iff h p _ _).mpr
    apply h.infinity.2
    refine ⟨ind.1,?_⟩
    intro t u
    obtain ⟨x,rfl⟩ := all_members h p u
    exact ind.2 x u
  · intro a m
    obtain ⟨x,u,g⟩ := h.foundation (incl h p a) (fun e => m (incl_inj h p e))
    obtain ⟨b,rfl⟩ := all_members h p u
    exact ⟨b,u,fun t => g (incl h p t)⟩

noncomputable def embedding : Inner (model h p) M :=
  ⟨inner_zf h p,h,incl h p,fun _ _ => Iff.rfl,fun _ _ m => all_members h p m⟩
end Brief824.Relative
