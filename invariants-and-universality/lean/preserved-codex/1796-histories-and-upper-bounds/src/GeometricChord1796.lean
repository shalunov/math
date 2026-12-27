import ScalarPowerOrder1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b x y t : MagnitudeCut s} (o : Curve s)

theorem Curve.geometric (n : a ≠ 0) (h : x*x = a*y) :
    (a+x)*o.atCut x ≤ x*o.atCut a + a*o.atCut y := by
  have p : o.atCut x * o.atCut x = o.atCut a * o.atCut y := by rw [← o.mul,h,o.mul]
  have k : (x*o.atCut a)*o.atCut x + (a*o.atCut x)*o.atCut a ≤
      (x*o.atCut a)*o.atCut a + (a*o.atCut x)*o.atCut x := by
    rcases val_compare a x with l|l
    · exact val_rearrange (o.ratio l) (o.mono l)
    rw [Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_comm (_ * o.atCut a * o.atCut a)]
    exact val_rearrange (o.ratio l) (o.mono l)
  apply val_cancel_mul (o.positive n)
  have e1 : o.atCut a * ((a+x)*o.atCut x) =
      x*o.atCut a*o.atCut x + a*o.atCut x*o.atCut a := by grind
  have e2 : o.atCut a * (x*o.atCut a + a*o.atCut y) =
      x*o.atCut a*o.atCut a + a*o.atCut x*o.atCut x := by
    rw [MagnitudeCut.mul_assoc a (o.atCut x),p]
    grind
  rw [e1,e2]
  exact k

def Curve.high (a b x : MagnitudeCut s) :=
  b*o.atCut x + a*o.atCut b + x*o.atCut a

def Curve.low (a b x : MagnitudeCut s) :=
  a*o.atCut x + b*o.atCut a + x*o.atCut b

def Curve.error (a b v : MagnitudeCut s) :=
  ∃ x, a ≤ x ∧ x ≤ b ∧ o.low a b x + v ≤ o.high a b x

theorem Curve.chord_step (hab : a ≤ b) {d : MagnitudeCut s} (nd : d ≠ 0)
    (endpt : d = a ∨ d = b) (eq : x*x = d*y) (hit : o.low a b x + t ≤ o.high a b x) :
    d * o.low a b y + (d+x)*t ≤ d * o.high a b y := by
  obtain ⟨u,eu⟩ := val_diff hab
  have k := val_add (val_mul (d+x) hit) (val_mul u (o.geometric nd eq))

  have formula : (d+x)*(o.low a b x + t) + u*((d+x)*o.atCut x) + d*o.high a b y =
      (d * o.low a b y + (d+x)*t) + ((d+x)*o.high a b x + u*(x*o.atCut d+d*o.atCut y)) := by
    unfold Curve.high Curve.low
    have r := congrArg (fun v => v * o.atCut a) eq
    have q := congrArg (fun v => v * o.atCut b) eq
    rcases endpt with v|v <;> subst d <;> subst b <;> grind
  apply val_cancel_add ((d+x)*o.high a b x + u*(x*o.atCut d+d*o.atCut y))
  rw [Lean.Grind.Semiring.add_comm _ (d * o.low a b y + (d+x)*t),← formula]
  exact val_add k (val_refl _)

end IU1796.History
