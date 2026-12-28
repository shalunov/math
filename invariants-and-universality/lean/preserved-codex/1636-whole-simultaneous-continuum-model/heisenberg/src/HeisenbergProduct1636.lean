import SummandsRelative1636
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

def wrap (x : Point G) (y : Point D) := V.ordered x.v y.v
def left (G : GroupCode V) (x : V.obj) := Point.read G (π₀ V x)
def right (D : GroupCode V) (x : V.obj) := Point.read D (π₁ V x)

@[simp] theorem wrap_left (x : Point G) (y : Point D) : left G (wrap x y) = x := by
  rw [left,wrap,π₀_pair,Point.read_v]
@[simp] theorem wrap_right (x : Point G) (y : Point D) : right D (wrap x y) = y := by
  rw [right,wrap,π₁_pair,Point.read_v]
theorem member (x : Point G) (y : Point D) : V.mem (wrap x y) (cross V G.carrier D.carrier) :=
  pair_mem x.mem y.mem

theorem unpack (a : V.mem x (cross V G.carrier D.carrier)) :
    ∃ (u : Point G) (v : Point D), x = wrap u v := by
  obtain ⟨i,j,b,c,rfl⟩ := (cross_spec V _ _ _).mp a
  exact ⟨⟨_,b⟩,⟨_,c⟩,rfl⟩

theorem leftD {u : 𝒳 → V.obj} (a : DF 𝒞 u) : DG 𝒞 (fun t => left G (u t)) :=
  DG.read (fieldDF _ false a)
theorem rightD {u : 𝒳 → V.obj} (a : DF 𝒞 u) : DG 𝒞 (fun t => right D (u t)) :=
  DG.read (fieldDF _ true a)

variable (b' : Bilinear G G D)
def mul (x y : V.obj) :=
  wrap (left G x * left G y) (right D x * right D y * b'.val (left G x) (left G y))
def neg (x : V.obj) :=
  wrap (left G x)⁻¹ ((right D x)⁻¹ * b'.val (left G x) (left G x))

theorem binary : Binary V (mul b') :=
  fun x y => ((leftD x).mul (leftD y)).val.ordered
    (((rightD x).mul (rightD y)).mul (b'.df (leftD x) (leftD y))).val
theorem unary : InternalFn V (neg b') :=
  fun x => (leftD x).inv.val.ordered ((rightD x).inv.mul (b'.df (leftD x) (leftD x))).val

theorem zero (x : Point G) : b'.val 1 x = 1 := by
  have e := b'.left 1 1 x
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)
theorem unit (x : Point G) : b'.val x 1 = 1 := by
  have e := b'.right x 1 1
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)
theorem inverse (x y : Point G) : b'.val x⁻¹ y = (b'.val x y)⁻¹ := by
  apply mul_left_cancel (a:=b'.val x y)
  rw [←b'.left,mul_inv_cancel,mul_inv_cancel,zero]

end Heisenberg
end Interval
end IU1636.Relative
