import DDNativeRowVariance
import DDNativeVarianceTwo

noncomputable section
open Function Equiv Set
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native
open scoped Classical

variable (T : Trees) (e : Tolerances) {n : Nat}

def highErrorTwo (j j' : Row T (n+1)) (s : Set (TapePair Letter)) (p : RowIx T e n × RowIx T e n) : ℝ :=
  (eventScore s (parentObs T e j p.1,parentObs T e j' p.2) -
    eventScore s (parentAfter T e j p.1,parentAfter T e j' p.2))^2

theorem two_row_variance (j j' : Row T (n+1)) (s : Set (TapePair Letter)) (K : Nat)
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ s ↔ y ∈ s)) :
    2 * mean (lowScore T e (n:=n) s) * (1 - mean (lowScore T e (n:=n) s)) ≤
      64 * mean (highErrorTwo T e j j' s) := by
  let a := angleAt T e n
  let : Nonempty (PhaseIx T e n) := ⟨⟨0,a.pos⟩⟩
  let : Nonempty (Site T e n) := ⟨⟨0,(DualGauge.actual T e n).c.property⟩⟩
  let : Nonempty (Row T n) := ⟨zeroRows T n⟩
  let : Nonempty (Fin (2^n)) := ⟨⟨0,pow_pos (by decide) _⟩⟩
  let : Nonempty (Fin (DualGauge.copies T e n-4)) := ⟨⟨0,by have h := enough_turns T e (n:=n); omega⟩⟩
  let : Nonempty (AllSheltered T e n) := ⟨⟨⟨0,a.pos⟩,⟨⟨0,pow_pos (by decide) _⟩,⟨0,a.pos⟩⟩,
    ⟨0,(DualGauge.actual T e n).c.property⟩,⟨0,by have h := enough_turns T e (n:=n); omega⟩,⟨0,a.pos⟩⟩⟩
  let : Nonempty (RowIx T e n) := ⟨chooseTick T e (Classical.choice inferInstance)⟩
  apply cylinder_variance_bound_two (beforeState T e j) (afterState T e j)
    (beforeState T e j') (afterState T e j') (full_choice_joint T e j) (full_choice_joint T e j') (chooseTick_inj T e) (chooseTick_card T e)
    (lowScore T e s) ?_ (highErrorTwo T e j j' s) ?_ ?_
  · intro z
    unfold lowScore eventScore
    split <;> simp
  · intro z
    unfold highErrorTwo
    positivity
  · intro x
    have hh (t : Int) (ht : -(K:Int) ≤ t) (ht' : t ≤ K) :
        -(widthAt T e n:Int) ≤ t ∧ t ≤ widthAt T e n := by
      have hj : (K:Int) ≤ widthAt T e n := by exact_mod_cast hK
      omega
    have h₁ := hlocal
      (parentObs T e j (chooseTick T e x.1), parentObs T e j' (chooseTick T e x.2))
      (stateTape T e (beforeState T e j x.1),stateTape T e (beforeState T e j' x.2))
      (fun t ht ht' => ⟨(chosen_observations T e j x.1 (hh t ht ht').1 (hh t ht ht').2).1,
        (chosen_observations T e j' x.2 (hh t ht ht').1 (hh t ht ht').2).1⟩)
    have h₂ := hlocal
      (parentAfter T e j (chooseTick T e x.1), parentAfter T e j' (chooseTick T e x.2))
      (stateTape T e (afterState T e j x.1),stateTape T e (afterState T e j' x.2))
      (fun t ht ht' => ⟨(chosen_observations T e j x.1 (hh t ht ht').1 (hh t ht ht').2).2,
        (chosen_observations T e j' x.2 (hh t ht ht').1 (hh t ht ht').2).2⟩)
    unfold lowScore highErrorTwo eventScore
    rw [propext h₁,propext h₂]

#print axioms two_row_variance
end ToralAbC.Nested.Descent.Shift.Paired
