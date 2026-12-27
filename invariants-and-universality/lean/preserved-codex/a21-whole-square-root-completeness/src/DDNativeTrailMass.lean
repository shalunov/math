import DDNativeDeepCopies
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel Decoration
open Descent.Shift.Paired.Native
open Equiv Function

variable (T : Trees) (e : Tolerances)

theorem trail_card_succ (b d : Nat) :
    Fintype.card (CopyTrail T e b (d+1)) = Fintype.card (ChildSlot T e (b+d)) *
      Fintype.card (CopyTrail T e b d) := by
  exact Fintype.card_prod _ _

theorem slot_card (n : Nat) :
    Fintype.card (ChildSlot T e n) =
      (angleAt T e n).q * Twist.blocks n (angleAt T e n).q *
        (actual T e n).c.val * (copies T e n-1) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  ac_rfl

def trailMass (b d : Nat) : ℝ :=
  ((Fintype.card (CopyTrail T e b d):ℝ)*(angleAt T e b).q) / (angleAt T e (b+d)).q

theorem trailMass_le_one (b d : Nat) : trailMass T e b d ≤ 1 := by
  have hqd : (0:ℝ) < (angleAt T e (b+d)).q := by exact_mod_cast (angleAt T e (b+d)).pos
  apply (div_le_one hqd).mpr
  exact_mod_cast (show Fintype.card (CopyTrail T e b d) * (angleAt T e b).q ≤
      (angleAt T e (b+d)).q by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective _ (trailIndex_injective T e b d))

theorem trailMass_step (b d : Nat) :
    trailMass T e b (d+1) =
      trailMass T e b d * (1 - 1/(copies T e (b+d):ℝ)) := by
  let n := b+d
  have hl := at_least_two T e n
  have hq : (0:ℝ) < (angleAt T e n).q := by exact_mod_cast (angleAt T e n).pos
  have hc : (0:ℝ) < (actual T e n).c.val := by exact_mod_cast (actual T e n).c.property
  have hB : (0:ℝ) < Twist.blocks n (angleAt T e n).q := by
    exact_mod_cast (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (angleAt T e n).pos)
  have hL : (0:ℝ) < copies T e n := by exact_mod_cast (show 0 < copies T e n by omega)
  unfold trailMass
  rw [show b+(d+1)=n+1 by omega, next_width_eq_parent T e n,trail_card_succ,slot_card]
  unfold parentWidth
  have hh : 1 ≤ copies T e (b+d) := (by decide : 1 ≤ 2).trans (at_least_two T e (b+d))
  simp only [Nat.cast_mul,Nat.cast_sub hh,Nat.cast_one]
  dsimp [n] at *
  field_simp [hq.ne',hc.ne',hB.ne',hL.ne']

theorem trailMass_lower (b d : Nat) : 1 - 1/(Scale.R b:ℝ) + 1/(Scale.R (b+d):ℝ) ≤
    trailMass T e b d := by
  induction d with
  | zero =>
    have hq : (0:ℝ) < (angleAt T e b).q := by exact_mod_cast (angleAt T e b).pos
    simp [trailMass,CopyTrail,hq.ne']
  | succ d ih =>
    let n := b+d
    have hR := R_step n
    have hLp : (0:ℝ) < copies T e n := by
      exact_mod_cast (show 0 < copies T e n by have h := at_least_two T e n; omega)
    have hc : (Scale.R (n+1):ℝ) ≤ copies T e n := by
      exact_mod_cast (show Scale.R (n+1) ≤ copies T e n by have h := many_copies T e n; omega)
    have hrp : (0:ℝ) < Scale.R (n+1) := by linarith [R_real (n+1)]
    have hRec := one_div_le_one_div_of_le hrp hc
    have hPos : 0 ≤ (1:ℝ)/(copies T e n:ℝ) := (one_div_pos.mpr hLp).le
    have hUpper := trailMass_le_one T e b d
    have hOne := mul_le_mul_of_nonneg_right hUpper hPos
    rw [one_mul] at hOne
    rw [trailMass_step]
    change 1-1/(Scale.R b:ℝ)+1/(Scale.R (n+1):ℝ) ≤
      trailMass T e b d * (1-1/(copies T e n:ℝ))
    have hRR := (R_recip (n+1)).1
    change 1-1/(Scale.R b:ℝ)+1/(Scale.R n:ℝ) ≤ trailMass T e b d at ih
    linarith [hR,hRec,hOne,hRR]

#print axioms trailMass_step
#print axioms trailMass_lower
end ToralAbC.Nested.DualGauge
