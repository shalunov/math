import RealLineGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} (c : AxisField s) {x y : M.obj} {a b : MagnitudeCut s}

def AxisField.mag (hx : M.mem x c.S) : MagnitudeCut s :=
  ⟨M.app c.A x,(c.abs.1.2 _ hx).1⟩

theorem AxisField.pos (x : MagnitudeCut s) : M.mem (positiveCode x) c.S :=
  (positive_rep _).mem c.line.signed

theorem AxisField.mag_pos (x : MagnitudeCut s) : c.mag (c.pos x) = x :=
  MagnitudeCut.unique (c.abs.2 _ _ _ (c.pos x) rfl)

theorem AxisField.mag_parts (hx : M.mem x c.S) (r : Parts x a b) : c.mag hx = a+b := by
  rcases r with ⟨v,rfl⟩|⟨v,rfl,_⟩
  · rw [Lean.Grind.Semiring.add_zero]
    exact MagnitudeCut.unique (c.abs.2 _ _ _ hx v)
  rw [Lean.Grind.Semiring.add_comm (0 : MagnitudeCut s),Lean.Grind.Semiring.add_zero]
  exact MagnitudeCut.unique (c.abs.2 _ _ _ hx v)

theorem AxisField.mag_zero (hx : M.mem x c.S) : c.mag hx = 0 ↔ x = c.group.id := by
  constructor
  · obtain ⟨a,b,p⟩ := parts_of s c.line.signed hx
    rw [c.mag_parts hx p]
    rcases p with ⟨e,rfl⟩|⟨_,rfl,k⟩
    · rw [Lean.Grind.Semiring.add_zero]
      rintro rfl
      exact e
    rw [Lean.Grind.Semiring.add_comm (0 : MagnitudeCut s),Lean.Grind.Semiring.add_zero]
    exact fun h => (k h).elim
  rintro rfl
  exact c.mag_pos 0

theorem AxisField.inv_rep (hx : M.mem x c.S) (p : Represents x a b) :
    Represents (c.group.inverse x) b a := by
  obtain ⟨u,v,q⟩ := c.line.reps (c.group.unary.2 _ hx).1
  have t := c.line.add.2 _ _ _ _ _ _ p q
  have k : joinVal M c.f x (M.app c.group.inv x) = positiveCode (0 : MagnitudeCut s) :=
    (c.group.inv_law _ hx).2
  rw [k] at t
  have l := t.cross (positive_rep 0)
  exact q.transfer (by grind)

theorem AxisField.mag_bound (hx : M.mem x c.S) (p : Represents x a b) : c.mag hx ≤ a+b := by
  obtain ⟨u,v,t,k⟩ := p
  rw [c.mag_parts hx t]
  rcases t with ⟨_,rfl⟩|⟨_,rfl,_⟩
  · have e : a+b = (u+0)+(b+b) := by grind
    rw [e]
    exact val_left _ _
  have e : a+b = (0+v)+(a+a) := by grind
  rw [e]
  exact val_left _ _

theorem AxisField.mag_add (hx : M.mem x c.S) (hy : M.mem y c.S) :
    c.mag (c.line.field.addition.closed hx hy) ≤ c.mag hx + c.mag hy := by
  obtain ⟨a,b,p⟩ := parts_of s c.line.signed hx
  obtain ⟨u,v,q⟩ := parts_of s c.line.signed hy
  rw [c.mag_parts hx p,c.mag_parts hy q,show a+b+(u+v) = a+u+(b+v) by grind]
  exact c.mag_bound _ (c.line.add.2 _ _ _ _ _ _ p.rep q.rep)

theorem AxisField.mag_inv (hx : M.mem x c.S) :
    c.mag (c.group.unary.2 _ hx).1 = c.mag hx := by
  have h : ∀ z, ∀ hz : M.mem z c.S, c.mag (c.group.unary.2 _ hz).1 ≤ c.mag hz := by
    intro z hz
    obtain ⟨a,b,p⟩ := parts_of s c.line.signed hz
    rw [c.mag_parts hz p,Lean.Grind.Semiring.add_comm]
    exact c.mag_bound _ (c.inv_rep hz p.rep)
  obtain ⟨a,b,p⟩ := parts_of s c.line.signed (c.group.unary.2 _ hx).1
  apply val_unique (h _ hx)
  rw [c.mag_parts (c.group.unary.2 _ hx).1 p,Lean.Grind.Semiring.add_comm]
  obtain ⟨u,v,k⟩ := c.line.reps hx
  have j := (c.inv_rep hx k).cross p.rep
  exact c.mag_bound hx (k.transfer (by grind))

end IU1796.Lower
