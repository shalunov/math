import DDNativeDeepObservations

noncomputable section
open Function Equiv Set
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native
open scoped Classical

variable (T : Trees) (e : Tolerances) {n : Nat}

theorem copyTrail_nonempty (b d : Nat) : Nonempty (CopyTrail T e b d) := by
  induction d with
  | zero => exact ⟨()⟩
  | succ d ih =>
    let a := angleAt T e (b+d)
    have hB : 0 < Twist.blocks (b+d) a.q := Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
    have hv : 0 < DualGauge.copies T e (b+d)-1 := by
      have h := at_least_two T e (b+d)
      omega
    obtain ⟨tr⟩ := ih
    exact ⟨⟨⟨⟨0,a.pos⟩,⟨0,hB⟩,⟨0,(DualGauge.actual T e (b+d)).c.property⟩,⟨0,hv⟩⟩,tr⟩⟩

theorem deep_choice_joint (d : Nat) (j : Row T ((n+1)+d)) (f g : State T e n → ℝ) :
    mean (fun x => f (deepBeforeState T e d j x) * g (deepAfterState T e d j x)) =
      mean f * mean g := by
  let : Nonempty (CopyTrail T e (n+1) d) := copyTrail_nonempty T e (n+1) d
  change av (fun x => f (deepBeforeState T e d j x) * g (deepAfterState T e d j x)) = av f * av g
  rw [av_pair]
  exact (av_congr fun tr => full_choice_joint T e (throughTrail T e (n+1) d j tr).1 f g).trans (av_const _)

def deepHighErrorTwo (d : Nat) (j j' : Row T ((n+1)+d)) (s : Set (TapePair Letter)) (p : DeeperRowIx T e n d × DeeperRowIx T e n d) : ℝ :=
  (eventScore s (deepParentObs T e d j p.1,deepParentObs T e d j' p.2) -
    eventScore s (deepParentAfter T e d j p.1,deepParentAfter T e d j' p.2))^2

theorem deep_two_row_variance (d : Nat) (j j' : Row T ((n+1)+d)) (s : Set (TapePair Letter)) (K : Nat)
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ s ↔ y ∈ s)) :
    2 * mean (lowScore T e (n:=n) s) * (1 - mean (lowScore T e (n:=n) s)) ≤
      64 * mean (deepHighErrorTwo T e d j j' s) := by
  let a := angleAt T e n
  let : Nonempty (PhaseIx T e n) := ⟨⟨0,a.pos⟩⟩
  let : Nonempty (Site T e n) := ⟨⟨0,(DualGauge.actual T e n).c.property⟩⟩
  let : Nonempty (Row T n) := ⟨zeroRows T n⟩
  let : Nonempty (Fin (2^n)) := ⟨⟨0,pow_pos (by decide) _⟩⟩
  let : Nonempty (Fin (DualGauge.copies T e n-4)) := ⟨⟨0,by have h := enough_turns T e (n:=n); omega⟩⟩
  let : Nonempty (AllSheltered T e n) := ⟨⟨⟨0,a.pos⟩,⟨⟨0,pow_pos (by decide) _⟩,⟨0,a.pos⟩⟩,
    ⟨0,(DualGauge.actual T e n).c.property⟩,⟨0,by have h := enough_turns T e (n:=n); omega⟩,⟨0,a.pos⟩⟩⟩
  let : Nonempty (CopyTrail T e (n+1) d) := copyTrail_nonempty T e (n+1) d
  let : Nonempty (DeepSelected T e n d) := inferInstance
  let : Nonempty (DeeperRowIx T e n d) := ⟨deepChooseTick T e d (Classical.choice inferInstance)⟩
  apply cylinder_variance_bound_two (deepBeforeState T e d j) (deepAfterState T e d j)
    (deepBeforeState T e d j') (deepAfterState T e d j') (deep_choice_joint T e d j) (deep_choice_joint T e d j') (deepChoose_injective T e d) (by simpa only [Fintype.card_fin] using deepChosen_card T e (n:=n) d)
    (lowScore T e s) ?_ (deepHighErrorTwo T e d j j' s) ?_ ?_
  · intro z
    unfold lowScore eventScore
    split <;> simp
  · intro z
    unfold deepHighErrorTwo
    positivity
  · intro x
    have hh (t : Int) (ht : -(K:Int) ≤ t) (ht' : t ≤ K) :
        -(widthAt T e n:Int) ≤ t ∧ t ≤ widthAt T e n := by
      have hj : (K:Int) ≤ widthAt T e n := by exact_mod_cast hK
      omega
    have h₁ := hlocal
      (deepParentObs T e d j (deepChooseTick T e d x.1), deepParentObs T e d j' (deepChooseTick T e d x.2))
      (stateTape T e (deepBeforeState T e d j x.1),stateTape T e (deepBeforeState T e d j' x.2))
      (fun t ht ht' => ⟨(deep_chosen_observations T e d j x.1 (hh t ht ht').1 (hh t ht ht').2).1,
        (deep_chosen_observations T e d j' x.2 (hh t ht ht').1 (hh t ht ht').2).1⟩)
    have h₂ := hlocal
      (deepParentAfter T e d j (deepChooseTick T e d x.1), deepParentAfter T e d j' (deepChooseTick T e d x.2))
      (stateTape T e (deepAfterState T e d j x.1),stateTape T e (deepAfterState T e d j' x.2))
      (fun t ht ht' => ⟨(deep_chosen_observations T e d j x.1 (hh t ht ht').1 (hh t ht ht').2).2,
        (deep_chosen_observations T e d j' x.2 (hh t ht ht').1 (hh t ht ht').2).2⟩)
    unfold lowScore deepHighErrorTwo eventScore
    rw [propext h₁,propext h₂]

#print axioms deep_two_row_variance
end ToralAbC.Nested.Descent.Shift.Paired
