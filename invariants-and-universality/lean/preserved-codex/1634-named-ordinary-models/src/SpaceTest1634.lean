import ActualTrace1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {A : Type (u+1)} {e : Env M A} {x : A → ZFSet.{u}}
    {φ : A → ZFSet.{u} → Prop}

def exMember (U : Space M) (hx : Slot e x) (h : Test e.more (fun v => φ v.2 v.1)) :
    Test e (fun w => ∃ t ∈ x w, φ w t) := Test.someIn U hx h

def allMember (U : Space M) (hx : Slot e x) (h : Test e.more (fun v => φ v.2 v.1)) :
    Test e (fun w => ∀ t ∈ x w, φ w t) := Test.every U hx h

def exModel (h : Test e.more (fun v => φ v.2 v.1)) :
    Test e (fun w => ∃ t ∈ M, φ w t) := Test.ex h

def allModel (h : Test e.more (fun v => φ v.2 v.1)) :
    Test e (fun w => ∀ t ∈ M, φ w t) := Test.all h

def raised {t : ZFSet.{u}} (h : Slot e (fun _ => t)) : Slot e.more (fun _ => t) := h.up

macro "space_def" U:term:max args:term:max : tactic => `(tactic|
  repeat' first
    | apply Test.and
    | apply Test.or
    | apply Test.iff
    | apply Test.not
    | apply Test.imp
    | apply exModel
    | apply allModel
    | apply exMember $U
    | apply allMember $U
    | apply markTest $U
    | apply Test.edge $U
    | apply Test.pairIs $U
    | apply Test.mem
    | apply Test.eq
    | apply subtest $U
    | exact input
    | exact Slot.new
    | exact Slot.new.up
    | exact Slot.new.up.up
    | exact Slot.new.up.up.up
    | exact Slot.new.up.up.up.up
    | exact Slot.new.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up
    | exact Slot.new.up.up.up.up.up.up.up.up.up.up.up.up
    | apply raised
    | exact parameter $args 0
    | exact parameter $args 1
    | exact parameter $args 2
    | exact parameter $args 3
    | exact parameter $args 4
    | exact parameter $args 5
    | exact parameter $args 6
    | exact parameter $args 7
    | exact parameter $args 8
    | exact parameter $args 9
    | exact parameter $args 10
    | exact parameter $args 11
    | exact parameter $args 12)

variable (U : Space M) {I Y F D Z : ZFSet.{u}}
include U in
theorem part_func (im : I ∈ M) (ym : Y ∈ M) (fm : F ∈ M) (dm : D ∈ M)
    (zm : Z ∈ M) :
    relation I Y (fun i y => ∃ z ∈ Z, pair i z ∈ F ∧ pair z y ∈ D) ∈ M := by
  have w := (two fm dm).cons zm
  have a := (w.cons ym).cons im
  exact relation_mem U im ym w (by space_def U a)

end IU1634.Internal
