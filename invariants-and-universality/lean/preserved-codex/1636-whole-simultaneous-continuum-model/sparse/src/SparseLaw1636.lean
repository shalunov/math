import SparseGroup1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}

def Sample (P' : Presentation V G.carrier) (Z A : V.obj) (u : V.obj → Point G) :=
  P'.Plot Z A (fun t => (u t).v)

structure Law (P' : Presentation V G.carrier) : Prop where
  mul : ∀ {Z A} {u v : V.obj → Point G}, Family V Z A → Sample P' Z A u → Sample P' Z A v →
    Sample P' Z A (fun t => u t * v t)
  inv : ∀ {Z A} {u : V.obj → Point G}, Family V Z A → Sample P' Z A u →
    Sample P' Z A (fun t => (u t)⁻¹)

namespace Sum
variable (B' : Sum G I)
abbrev get (x : Point B'.H) (i) := point G x.v i

theorem map (x : Point B'.H) : V.Map x.v I G.carrier := ((B'.carrier _).mp x.mem).1
theorem bound (x : Point B'.H) : FiniteSet V (support V I G.id x.v) := ((B'.carrier _).mp x.mem).2

theorem df {u : 𝒳 → Point B'.H} {v : 𝒳 → V.obj} (a : DG 𝒞 u) (b : DF 𝒞 v) :
    DG 𝒞 (fun t => B'.get (u t) (v t)) := DG.read (a.val.ev b)

theorem ext {x y : Point B'.H} (h : ∀ i, V.mem i I → B'.get x i = B'.get y i) : x=y :=
  Point.ext (point_ext (B'.map x) (B'.map y) h)

theorem times (b : V.mem i I) (x y : Point B'.H) :
    B'.get (x*y) i = B'.get x i * B'.get y i := B'.product _ _ _ b

theorem one (b : V.mem i I) : B'.get 1 i = 1 := by
  apply mul_left_cancel (a:=B'.get 1 i)
  rw [←B'.times b,one_mul,mul_one]

theorem inverse (b : V.mem i I) (x : Point B'.H) : B'.get x⁻¹ i = (B'.get x i)⁻¹ := by
  apply mul_left_cancel (a:=B'.get x i)
  rw [←B'.times b,mul_inv_cancel,mul_inv_cancel,B'.one b]

theorem at_val (b : V.mem i I) (x : Point B'.H) : (B'.get x i).v = V.ev x.v i :=
  point_v (B'.map x) b

theorem nonzero (b : V.mem i I) (x : Point B'.H) :
    V.ev x.v i ≠ G.id ↔ B'.get x i ≠ 1 := by
  rw [←B'.at_val b]
  exact not_congr ⟨fun h => Point.ext h,congrArg Point.v⟩
end Sum

theorem Layout.at_plot (B' : Sum G I) {R' : Presentation V B'.H.carrier}
    (l : Layout Q' P'' G.id R') {u : V.obj → Point B'.H}
    (a : Family V Z A) (b : Sample R' Z A u) (d : Q'.Plot Z A α) :
    Sample P'' Z A (fun t => B'.get (u t) (α t)) :=
  plot_congr _ (l.evaluate a b d) (β:=fun t => (B'.get (u t) (α t)).v)
    (fun t => (B'.df (u:=fun _ => u _) (b.1 t) (d.1 t)).val)
    (fun _ h => (B'.at_val (d.2.1 _ h) _).symm)
end Sparse
end Interval
end IU1636.Relative
