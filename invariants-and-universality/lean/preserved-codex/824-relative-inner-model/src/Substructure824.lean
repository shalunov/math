import ClassSets824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

abbrev Carrier (M : Sets.{u}) (p : M.obj) := {x : M.obj // inside M p x}
variable (p : M.obj)
noncomputable def innerApp (x : M.obj) : Carrier M p := by
  classical
  exact if e : inside M p x then ⟨x,e⟩ else ⟨M.empty,empty_mem h p⟩

noncomputable def model : Sets.{u} where
  obj := Carrier M p
  mem := fun x y => M.mem x.val y.val
  empty := ⟨_,empty_mem h p⟩
  pair := fun x y => ⟨_,pairing h x.property y.property⟩
  sUnion := fun x => ⟨_,unions h x.property⟩
  power := fun x => ⟨Classical.choose (inner_power h x.property),
    (Classical.choose_spec (inner_power h x.property)).1⟩
  app := fun x y => innerApp h p (M.app x.val y.val)
  omega := ⟨_,omega_mem h p⟩
  omegaOne := ⟨_,empty_mem h p⟩
  omegaTwo := ⟨_,empty_mem h p⟩
  K := ⟨_,empty_mem h p⟩

def incl (x : (model h p).obj) : M.obj := (show Carrier M p from x).val
theorem belongs (x : (model h p).obj) : inside M p (incl h p x) :=
  (show Carrier M p from x).property

theorem intro_obj {x : M.obj} (e : inside M p x) : ∃ y, incl h p y = x :=
  ⟨(⟨x,e⟩ : Carrier M p),rfl⟩

theorem all_members {y : (model h p).obj} {x : M.obj} (m : M.mem x (incl h p y)) :
    ∃ z, incl h p z = x := intro_obj h p (member_closed h (belongs h p y) m)

theorem incl_inj {x y : (model h p).obj} (e : incl h p x = incl h p y) : x = y :=
  Subtype.ext e

theorem incl_eq (x y : (model h p).obj) : incl h p x = incl h p y ↔ x = y :=
  ⟨incl_inj h p,congrArg _⟩

theorem sub_iff (x y : (model h p).obj) :
    (model h p).sub x y ↔ M.sub (incl h p x) (incl h p y) := by
  constructor
  · intro e t m
    obtain ⟨z,rfl⟩ := all_members h p m
    exact e z m
  · exact fun e t m => e (incl h p t) m

theorem outer_holds (s : Nat → (model h p).obj) (f : Formula) :
    f.holds (model h p).mem s ↔ interp M (inside M p) (fun i => incl h p (s i)) f := by
  induction f generalizing s with
  | eq i j => exact (incl_eq h p _ _).symm
  | mem | bot => exact Iff.rfl
  | imp f g ih jh => exact imp_congr (ih _) (jh _)
  | all f ih =>
    rw [all_ok,interp]
    have e : ∀ x, f.holds (model h p).mem (push x s) ↔
        interp M (inside M p) (push (incl h p x) (fun i => incl h p (s i))) f := by
      intro x
      rw [ih]
      exact interp_agree _ _ fun i _ => by cases i <;> rfl
    constructor
    · intro q x u
      obtain ⟨z,rfl⟩ := intro_obj h p u
      exact (e _).mp (q z)
    · exact fun q x => (e _).mpr (q _ (belongs h p x))

theorem one_holds (s : Nat → (model h p).obj) (f : Formula) (x : (model h p).obj) :
    f.holds (model h p).mem (push x s) ↔
    interp M (inside M p) (push (incl h p x) fun i => incl h p (s i)) f :=
  (outer_holds h p _ _).trans (interp_agree _ _ fun i _ => by cases i <;> rfl)
theorem two_holds (s : Nat → (model h p).obj) (f : Formula) (x y : (model h p).obj) :
    f.holds (model h p).mem (push y (push x s)) ↔ interp M (inside M p)
      (push (incl h p y) (push (incl h p x) fun i => incl h p (s i))) f :=
  (one_holds h p _ _ _).trans (interp_agree _ _ fun i _ => by
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl)
end Brief824.Relative
