import DDNativeBridge
import DDNativeVariance
import DDNativeContiguous

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

abbrev Local {T : Trees} {e : Tolerances} (n : Nat) :=
  (PhaseIx T e n × PhaseIx T e n) × Site T e n

abbrev RepeatChoice (T : Trees) (e : Tolerances) (n : Nat) :=
  PhaseIx T e n × Fin (2^n) × Fin (DualGauge.copies T e n-4) × Local (T:=T) (e:=e) n

abbrev AllSheltered (T : Trees) (e : Tolerances) (n : Nat) :=
  Selection n (angleAt T e n) (countCols T e n) (DualGauge.copies T e n)

def reorderChoices : RepeatChoice T e n ≃ AllSheltered T e n where
  toFun := fun ⟨m,h,k,⟨i,r⟩,z⟩ => ⟨m,⟨h,i⟩,z,k,r⟩
  invFun := fun ⟨m,⟨h,i⟩,z,k,r⟩ => ⟨m,h,k,⟨i,r⟩,z⟩
  left_inv := by rintro ⟨m,h,k,⟨i,r⟩,z⟩; rfl
  right_inv := by rintro ⟨m,⟨h,i⟩,z,k,r⟩; rfl

theorem enough_turns : 8 ≤ DualGauge.copies T e n := by
  have h := many_copies T e n
  have h' := R_large (n+1)
  omega

def beforeState (j : Row T (n+1)) : AllSheltered T e n → State T e n :=
  fun ⟨m,⟨h,i⟩,z,_,r⟩ => oscBefore T e j m h ((i,r),z)

def afterState (j : Row T (n+1)) : AllSheltered T e n → State T e n :=
  fun ⟨m,⟨h,i⟩,z,_,r⟩ => oscAfter T e j m h ((i,r),z)

theorem full_choice_joint (j : Row T (n+1)) (f g : State T e n → ℝ) :
    mean (fun x => f (beforeState T e j x) * g (afterState T e j x)) = mean f * mean g := by
  let : Nonempty (PhaseIx T e n) := ⟨⟨0,(angleAt T e n).pos⟩⟩
  let : Nonempty (Fin (2^n)) := ⟨⟨0,pow_pos (by decide) _⟩⟩
  let : Nonempty (Fin (DualGauge.copies T e n-4)) := ⟨⟨0,by have h := enough_turns T e (n:=n); omega⟩⟩
  change av (fun x => f (beforeState T e j x) * g (afterState T e j x)) = av f * av g
  rw [← av_equiv (reorderChoices T e)]
  rw [av_pair]
  apply Eq.trans (av_congr (fun m => ?_)) (av_const _)
  rw [av_pair]
  apply Eq.trans (av_congr (fun h => ?_)) (av_const _)
  rw [av_pair]
  apply Eq.trans (av_congr (fun k => ?_)) (av_const _)
  change mean (fun z => f (oscBefore T e j m h z) * g (oscAfter T e j m h z)) = mean f * mean g
  rw [actual_joint_law T e j m h (fun x => f x.1 * g x.2)]
  exact mean_product f g

#print axioms full_choice_joint
end ToralAbC.Nested.Descent.Shift.Paired
