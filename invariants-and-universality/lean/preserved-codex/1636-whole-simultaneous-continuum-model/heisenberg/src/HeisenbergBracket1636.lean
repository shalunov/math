import HeisenbergTwist1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Heisenberg
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}

theorem comm (b : Bilinear G G D) (a : Abelian D) (x y z : Point G) : b.val ⁅x,y⁆ z = 1 := by
  rw [commutatorElement_def,b.left,b.left,b.left,inverse,inverse,
    mul_assoc (b.val x z),a (b.val y z),←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel]

namespace Twist
variable (A' : Twist b')
theorem bracket (a : Abelian D) (x y : Point G) (u v : Point D) :
    ⁅A'.pair x u,A'.pair y v⁆ = A'.pair ⁅x,y⁆ (b'.val x y * (b'.val y x)⁻¹) := by
  let : CommGroup (Point D) := { (inferInstance : Group (Point D)) with mul_comm := a }
  apply mul_right_cancel (b:=A'.pair y v * A'.pair x u)
  rw [show ∀ m n : Point A'.H, ⁅m,n⁆ * (n*m) = m*n by
    intro m n;rw [commutatorElement_def];group]
  rw [A'.product,A'.product,A'.product,comm _ a,mul_one,
    show ⁅x,y⁆ * (y*x) = x*y by rw [commutatorElement_def];group]
  congr 1
  calc
    _ = u*v*b'.val x y * ((b'.val y x)⁻¹ * b'.val y x) := by rw [inv_mul_cancel,mul_one]
    _ = _ := by ac_rfl

def includeOutput : Arrow D A'.H where
  val x := A'.pair 1 x
  df h := A'.pairD (DG.const _ _) h
  times x y := by rw [A'.product,zero,mul_one,mul_one]

theorem central (a : Abelian D) (x : Point D) (y : Point A'.H) :
    A'.pair 1 x * y = y * A'.pair 1 x := by
  obtain ⟨u,v,rfl⟩ := A'.decompose y
  rw [A'.product,A'.product,zero,Heisenberg.unit,one_mul,mul_one,a x,mul_one,mul_one]

theorem two (a : Abelian D) (g : Abelian G) :
    ∀ x y z : Point A'.H, ⁅⁅x,y⁆,z⁆ = 1 := by
  intro x y z
  obtain ⟨x,u,rfl⟩ := A'.decompose x
  obtain ⟨y,v,rfl⟩ := A'.decompose y
  rw [A'.bracket a,commutatorElement_eq_one_iff_mul_comm.mpr (g x y)]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (A'.central a _ _)
end Twist

end Heisenberg
end Interval
end IU1636.Relative
