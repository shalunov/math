import SignedSquares1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} (c : AxisField s) {x y : M.obj} {a b : MagnitudeCut s}

theorem AxisField.half {t} (ht : M.mem t c.S)
    (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s)) :
    (1+1)*c.mag ht = 1 := by
  obtain ⟨u,v,p⟩ := parts_of s c.line.signed ht
  have q := c.line.add.2 _ _ _ _ _ _ p.rep p.rep
  rw [e] at q
  have r := q.cross (positive_rep 1)
  rw [c.mag_parts ht p]
  rcases p with ⟨_,rfl⟩|⟨_,rfl,_⟩
  · grind
  have k := val_left (1 : MagnitudeCut s) (v+v)
  rw [Lean.Grind.Semiring.add_comm 1,← r,Lean.Grind.Semiring.add_zero,
    Lean.Grind.Semiring.add_zero] at k
  exact (val_nonzero s (val_unique k (val_zero _))).elim

theorem AxisField.bisection {t} (ht : M.mem t c.S)
    (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s))
    (hx : M.mem x c.S) (hy : M.mem y c.S) :
    let u := c.mag (c.line.field.product.closed ht (c.line.field.addition.closed hx hy))
    let v := c.mag (c.line.field.product.closed ht
      (c.line.field.addition.closed hx (c.group.unary.2 _ hy).1))
    (1+1)*(u*u+v*v) = c.mag hx*c.mag hx + c.mag hy*c.mag hy := by
  dsimp only
  rw [c.mag_mul ht (c.line.field.addition.closed hx hy),
    c.mag_mul ht (c.line.field.addition.closed hx (c.group.unary.2 _ hy).1)]
  have r := c.parallelogram hx hy
  dsimp only at r
  have k := c.half ht e
  grind

end IU1796.Lower
