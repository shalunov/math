import Parameter824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def cut (f : Formula) := both (.mem 0 1) (rename f (push 0 (fun i => i+2)))
def imageF (f : Formula) :=
  someQ (both (.mem 0 2) (rename f (push 1 (push 0 (fun i => i+3)))))

theorem cut_ok (P : M.obj → Prop) (v : Nat → M.obj) (f : Formula) (A x : M.obj) :
    interp M P (push x (push A v)) (cut f) ↔ M.mem x A ∧ interp M P (push x v) f := by
  rw [cut,interp_both,rename_ok,interp]
  refine and_congr Iff.rfl ?_
  exact interp_agree _ _ fun i _ => by cases i <;> rfl

theorem image_ok (P : M.obj → Prop) (v : Nat → M.obj) (f : Formula) (A y : M.obj) :
    interp M P (push y (push A v)) (imageF f) ↔
      ∃ x, P x ∧ M.mem x A ∧ interp M P (push y (push x v)) f := by
  rw [imageF,interp_some]
  apply exists_congr
  intro x
  rw [interp_both,rename_ok,interp]
  refine and_congr Iff.rfl (and_congr Iff.rfl (interp_agree _ _ ?_))
  intro i _
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem on_push {X x : M.obj} {v : Nat → M.obj} (u : M.mem x X) (e : ∀ i, M.mem (v i) X) :
    ∀ i, M.mem (push x v i) X := by
  intro i
  cases i
  · exact u
  · exact e _

variable {p A : M.obj}
include h
theorem class_separation (f : Formula) (s : Nat → M.obj) (ms : ∀ i, inside M p (s i))
    (ma : inside M p A) :
    ∃ B, inside M p B ∧ ∀ x, M.mem x B ↔ M.mem x A ∧ interp M (inside M p) (push x s) f := by
  obtain ⟨a,X,t,o,l,m,r,d,u⟩ := accommodate h f s ms ma (width f)
  obtain ⟨B,y,b⟩ := build_inside h o l (cut f) (push A t) (on_push m r)
  refine ⟨B,y,?_⟩
  intro x
  have i : M.mem x A → M.mem x X := transitive h o l _ m _
  have z : M.mem x A → (interp M (inside M p) (push x s) f ↔
      interp M (fun x => M.mem x X) (push x t) f) := by
    intro q
    refine Iff.trans (interp_agree _ _ ?_) (reflection h o l u _ (on_push (i q) r))
    intro j w
    cases j with
    | zero => rfl
    | succ j => exact d j (Nat.lt_of_succ_lt w)
  rw [b,cut_ok]
  exact ⟨fun v => ⟨v.2.1,(z v.2.1).mpr v.2.2⟩,fun v => ⟨i v.1,v.1,(z v.1).mp v.2⟩⟩

theorem class_replacement (f : Formula) (s : Nat → M.obj) (ms : ∀ i, inside M p (s i))
    (ma : inside M p A)
    (total : ∀ x, M.mem x A → ∃ y, inside M p y ∧ interp M (inside M p) (push y (push x s)) f ∧
      ∀ z, inside M p z → interp M (inside M p) (push z (push x s)) f → z = y) :
    ∃ B, inside M p B ∧ ∀ y, M.mem y B ↔ inside M p y ∧
      ∃ x, M.mem x A ∧ interp M (inside M p) (push y (push x s)) f := by
  obtain ⟨a,X,t,o,l,m,r,d,u⟩ := accommodate h (.all (neg f)) s ms ma (width f)
  have v : adequate M p X f := by
    intro w e n
    obtain ⟨g,q,z,k⟩ := u w e n
    exact ⟨g,q,z,k.1.1⟩
  have i : ∀ x, M.mem x A → M.mem x X := transitive h o l _ m
  have same : ∀ x y, interp M (inside M p) (push y (push x s)) f ↔
      interp M (inside M p) (push y (push x t)) f := by
    intro x y
    apply interp_agree
    intro j w
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j => exact d j (by omega)
  have z : ∀ x y, M.mem x A → M.mem y X →
      (interp M (inside M p) (push y (push x s)) f ↔
        interp M (fun x => M.mem x X) (push y (push x t)) f) :=
    fun x y b e => (same x y).trans (reflection h o l v _ (on_push e (on_push (i x b) r)))
  have range : ∀ x y, M.mem x A → inside M p y →
      interp M (inside M p) (push y (push x s)) f → M.mem y X := by
    intro x y b j e
    obtain ⟨w,_,_,g⟩ := total x b
    apply Classical.byContradiction
    intro bad
    have t' := reflection h o l u _ (on_push (i x b) r)
    have none : interp M (fun x => M.mem x X) (push x t) (.all (neg f)) := by
      intro c d' y'
      have k := g _ ⟨_,_,o,l,d'⟩ ((z x c b d').mpr y')
      exact bad ((k.trans (g y j e).symm) ▸ d')
    exact t'.mpr none y j ((same x y).mp e)
  obtain ⟨B,y,b⟩ := build_inside h o l (imageF f) (push A t) (on_push m r)
  refine ⟨B,y,?_⟩
  intro w
  rw [b,image_ok]
  constructor
  · rintro ⟨j,x,_,k,e⟩
    exact ⟨⟨_,_,o,l,j⟩,x,k,(z x w k j).mpr e⟩
  · rintro ⟨j,x,k,e⟩
    have n := range x w k j e
    exact ⟨n,x,i _ k,k,(z x w k n).mp e⟩
end Brief824.Relative
