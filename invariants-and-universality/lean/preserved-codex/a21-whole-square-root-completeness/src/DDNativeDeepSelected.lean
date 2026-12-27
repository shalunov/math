import DDNativeTrailMass
import DDNativeRowsVarianceTwo

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

abbrev DeepSelected (n d : Nat) := CopyTrail T e (n+1) d × AllSheltered T e n

def deepChooseTick (d : Nat) (x : DeepSelected T e n d) :
    Fin (angleAt T e ((n+1)+d)).q :=
  trailIndex T e (n+1) d (x.1, Fin.cast (next_width_eq_parent T e n).symm (chooseTick T e x.2))

theorem deepChoose_injective (d : Nat) : Injective (deepChooseTick T e (n:=n) d) := by
  intro x y h
  have h := trailIndex_injective T e (n+1) d h
  apply Prod.ext
  · have hh := congrArg Prod.fst h
    exact hh
  · apply chooseTick_inj T e
    have ht := congrArg Prod.snd h
    have hh := congrArg Fin.val ht
    exact Fin.ext hh

theorem chosen_card_lower_six :
    (angleAt T e (n+1)).q ≤ 6 * Fintype.card (AllSheltered T e n) := by
  let q := (angleAt T e n).q
  let l := DualGauge.copies T e n
  let c := countCols T e n
  have hl : 12 ≤ l := by
    have H := many_copies T e n
    have HH := R_large (n+1)
    dsimp [l]; omega
  have hg : 4*l ≤ 6*(l-4) := by omega
  have h := Nat.mul_le_mul_left (q*(2^n*q)*c*q) hg
  rw [next_width_eq_parent, parentWidth,Twist.blocks_eq,Twist.M]
  simp only [AllSheltered,Selection,Fintype.card_prod,Fintype.card_fin]
  change q*(4*(2^n*q))*c*l*q ≤ 6*(q*((2^n*q)*(c*((l-4)*q))))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem deepChosen_card (d : Nat) :
    (angleAt T e ((n+1)+d)).q ≤ 8 * Fintype.card (DeepSelected T e n d) := by
  let q := (angleAt T e (n+1)).q
  let q' := (angleAt T e ((n+1)+d)).q
  let c := Fintype.card (CopyTrail T e (n+1) d)
  let k := Fintype.card (AllSheltered T e n)
  have hr : (3/4:ℝ) ≤ trailMass T e (n+1) d := by
    have ha := trailMass_lower T e (n+1) d
    have hb := (R_recip (n+1)).2
    have hc := (R_recip ((n+1)+d)).1
    linarith
  change 3/4 ≤ (c:ℝ)*(q:ℝ)/(q':ℝ) at hr
  have hq' : (0:ℝ) < q' := by exact_mod_cast (angleAt T e ((n+1)+d)).pos
  rw [le_div_iff₀ hq'] at hr
  have hq : (q:ℝ) ≤ 6*k := by exact_mod_cast chosen_card_lower_six T e (n:=n)
  have hh := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ c)
  have he : (q':ℝ) ≤ 8*((c:ℝ)*(k:ℝ)) := by linarith only [hr,hh]
  rw [Fintype.card_prod]
  exact_mod_cast he

#print axioms deepChoose_injective
#print axioms deepChosen_card
end ToralAbC.Nested.Descent.Shift.Paired
