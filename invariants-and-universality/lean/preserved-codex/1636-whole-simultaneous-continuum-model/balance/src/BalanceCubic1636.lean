import BalanceDefinable1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

structure Cubic (G : GroupCode V) where
  br : Point G → Point G → Point G
  df : ∀ {X : Type} {D : V.Ctx X} {f g : X → Point G},
    DG D f → DG D g → DG D (fun x => br (f x) (g x))
  comm : ∀ ⦃x y⦄, br x y = 1 → x*y = y*x
  swap : ∀ x y, (br x y)⁻¹ = br y x
  zero : ∀ x, br 1 x = 1
  neg : ∀ x y, br x⁻¹ y = (br x y)⁻¹
  step : ∀ x y z, x * br y z = br y z * x → br (x*y) z = br y z * br x z
  repeated : ∀ x y, br (br x y) y = 1
  rotate : ∀ x y z, br (br x y) z = br (br z x) y
  cube : ∀ x y z, br (br x y) z * br (br x y) z * br (br x y) z = 1
  four : ∀ x y z t, br (br (br x y) z) t = 1

namespace Cubic
variable (c : Cubic G) {x y z : Point G}

def Central (x : Point G) := ∀ y, c.br x y = 1
def Second (x : Point G) := ∀ y, c.Central (c.br x y)
def Layer (x : Point G) := c.Second x ∧ ∀ y, c.Second y → c.br x y = 1

theorem flip (h : c.br x y = 1) : c.br y x = 1 := by rw [←c.swap,h,inv_one]
theorem trivial (x : Point G) : c.br x 1 = 1 := c.flip (c.zero _)
theorem minus (x y : Point G) : c.br x y⁻¹ = (c.br x y)⁻¹ := by
  rw [←c.swap y⁻¹,c.neg,c.swap]

theorem z_unit : c.Central 1 := c.zero
theorem z_add (a : c.Central x) (b : c.Central y) : c.Central (x*y) := by
  intro z
  rw [c.step _ _ _ (c.comm (a _)),a,b,mul_one]
theorem z_neg (a : c.Central x) : c.Central x⁻¹ := by
  intro y
  rw [c.neg,a,inv_one]

theorem product (x : Point G) (h : c.Second y) (z : Point G) :
    c.br (x*y) z = c.br x z * c.br y z := by
  rw [c.step _ _ _ (c.comm (h z x)).symm,c.comm (h z (c.br x z))]

theorem productR (x y : Point G) (h : c.Second z) :
    c.br x (y*z) = c.br x y * c.br x z := by
  rw [←c.swap (y*z),c.product _ h,mul_inv_rev,c.swap,c.swap]
  have e : c.Central (c.br x z) := by rw [←c.swap z]; exact c.z_neg (h _)
  exact c.comm (e _)

theorem pair (x y : Point G) : c.Layer (c.br x y) :=
  ⟨c.four x y,fun z h => (c.rotate x y z).trans (h x y)⟩

theorem central (a : c.Central x) : c.Layer x :=
  ⟨fun y => by rw [a]; exact c.z_unit,fun y _ => a y⟩

theorem add (a : c.Layer x) (b : c.Layer y) : c.Layer (x*y) := by
  constructor
  · intro z
    rw [c.product _ b.1]
    exact c.z_add (a.1 _) (b.1 _)
  intro z h
  rw [c.product _ b.1,a.2 z h,b.2 z h,mul_one]

theorem inverse (a : c.Layer x) : c.Layer x⁻¹ := by
  constructor
  · intro z
    rw [c.neg]
    exact c.z_neg (a.1 _)
  intro z h
  rw [c.neg,a.2 z h,inv_one]

theorem exchange (a : c.Layer x) (b : c.Layer y) : x*y = y*x := c.comm (a.2 _ b.1)

end Cubic

end Balance
end Interval
end IU1636.Relative
