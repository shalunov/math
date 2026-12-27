import ChordLimit1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b x y t u : MagnitudeCut s} (o : Curve s)

theorem Curve.interpolate_ordered (hab : a ≤ b) (eq : (t+u)*x = t*a + u*b) :
    (t+u)*o.atCut x ≤ t*o.atCut a + u*o.atCut b := by
  by_cases n : t+u = 0
  · rw [n,Lean.Grind.Semiring.zero_mul]
    exact val_zero _
  have l : a ≤ x := by
    apply val_cancel_mul n
    rw [eq,Lean.Grind.Semiring.right_distrib]
    exact val_add (val_refl _) (val_mul _ hab)
  have r : x ≤ b := by
    apply val_cancel_mul n
    rw [eq,Lean.Grind.Semiring.right_distrib]
    exact val_add (val_mul _ hab) (val_refl _)
  by_cases ha : a = b
  · have h : x = b := val_unique r (ha ▸ l)
    rw [ha,h,Lean.Grind.Semiring.right_distrib]
    exact val_refl _
  have nb : b ≠ 0 := fun p => ha (val_unique (p ▸ hab) (val_zero _) |>.trans p.symm)
  by_cases na : a = 0
  · subst a
    rw [Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_comm 0,Lean.Grind.Semiring.add_zero] at eq
    rw [o.zero,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_comm 0,Lean.Grind.Semiring.add_zero]
    apply val_cancel_mul nb
    have h := val_mul (t+u) (o.ratio r)
    rw [← MagnitudeCut.mul_assoc (t+u) x,eq] at h
    rw [show b*((t+u)*o.atCut x) = (t+u)*(b*o.atCut x) by grind,
      show b*(u*o.atCut b) = (u*b)*o.atCut b by grind]
    exact h
  obtain ⟨v,hv⟩ := val_diff hab
  have nv : v ≠ 0 := by
    intro p
    rw [p,Lean.Grind.Semiring.add_zero] at hv
    exact ha hv
  have k := val_mul (t+u) (o.chord na l r)
  let d := (t+u)*(a*o.atCut x+a*o.atCut b)+ (t*a+u*a)*o.atCut a
  have left : (t+u)*o.high a b x = d + v*((t+u)*o.atCut x) + (u*v)*o.atCut a := by
    unfold Curve.high d
    rw [Lean.Grind.Semiring.left_distrib,← MagnitudeCut.mul_assoc (t+u) x,eq]
    subst b
    grind
  have right : (t+u)*o.low a b x = d + v*(t*o.atCut a+u*o.atCut b) + (u*v)*o.atCut a := by
    unfold Curve.low d
    rw [Lean.Grind.Semiring.left_distrib,← MagnitudeCut.mul_assoc (t+u) x,eq]
    subst b
    grind
  rw [left,right,Lean.Grind.Semiring.add_comm (_ + _),Lean.Grind.Semiring.add_comm (d + v*(_+_))] at k
  exact val_cancel_mul nv (val_cancel_add d (val_cancel_add _ k))

theorem Curve.interpolate (eq : (t+u)*x = t*a + u*b) :
    (t+u)*o.atCut x ≤ t*o.atCut a + u*o.atCut b := by
  rcases val_compare a b with k|k
  · exact o.interpolate_ordered k eq
  rw [Lean.Grind.Semiring.add_comm t,Lean.Grind.Semiring.add_comm (t*_)] at eq
  rw [Lean.Grind.Semiring.add_comm t,Lean.Grind.Semiring.add_comm (t*_)]
  exact o.interpolate_ordered k eq

end IU1796.History
