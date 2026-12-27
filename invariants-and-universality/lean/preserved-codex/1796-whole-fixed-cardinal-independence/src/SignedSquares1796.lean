import AbsoluteCoordinates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} (c : AxisField s) {x y : M.obj} {a b : MagnitudeCut s}

theorem AxisField.mag_polarity (hx : M.mem x c.S) (r : Represents x a b) (p : a = 0 ∨ b = 0) :
    c.mag hx = a+b := by
  obtain ⟨i,j,h,k⟩ := r
  rw [c.mag_parts hx h]
  rcases h with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> rcases p with rfl|rfl
  · have u := val_unique (val_trans (val_left b i) (by rw [← k,Lean.Grind.Semiring.add_zero]; exact val_refl _)) (val_zero _)
    grind
  · grind
  · grind
  have u := val_unique (val_trans (val_left a j) (by rw [k,Lean.Grind.Semiring.add_zero]; exact val_refl _)) (val_zero _)
  grind

theorem AxisField.mag_mul (hx : M.mem x c.S) (hy : M.mem y c.S) :
    c.mag (c.line.field.product.closed hx hy) = c.mag hx * c.mag hy := by
  obtain ⟨a,b,p⟩ := parts_of s c.line.signed hx
  obtain ⟨u,v,q⟩ := parts_of s c.line.signed hy
  have r := c.line.mul.2 _ _ _ _ _ _ p.rep q.rep
  have j : a*u+b*v = 0 ∨ a*v+b*u = 0 := by
    rcases p with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> rcases q with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> grind
  rw [c.mag_polarity _ r j,c.mag_parts hx p,c.mag_parts hy q]
  grind

theorem AxisField.mag_square (hx : M.mem x c.S) (p : Represents x a b) :
    c.mag hx*c.mag hx + (a*b+b*a) = a*a+b*b := by
  have q := c.line.mul.2 _ _ _ _ _ _ p p
  obtain ⟨i,j,h⟩ := parts_of s c.line.signed hx
  have k := c.line.mul.2 _ _ _ _ _ _ h.rep h.rep
  have t := q.cross k
  rw [c.mag_parts hx h]
  rcases h with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> grind

theorem AxisField.parallelogram (hx : M.mem x c.S) (hy : M.mem y c.S) :
    let u := c.mag (c.line.field.addition.closed hx hy)
    let v := c.mag (c.line.field.addition.closed hx (c.group.unary.2 _ hy).1)
    u*u + v*v = (1+1)*(c.mag hx*c.mag hx+c.mag hy*c.mag hy) := by
  obtain ⟨i,j,p⟩ := parts_of s c.line.signed hx
  obtain ⟨k,l,q⟩ := parts_of s c.line.signed hy
  have r := c.mag_square (c.line.field.addition.closed hx hy) (c.line.add.2 _ _ _ _ _ _ p.rep q.rep)
  have t := c.mag_square (c.line.field.addition.closed hx (c.group.unary.2 _ hy).1) (c.line.add.2 _ _ _ _ _ _ p.rep (c.inv_rep hy q.rep))
  have a' := c.mag_square hx p.rep
  have b' := c.mag_square hy q.rep
  dsimp only
  grind

end IU1796.Lower
