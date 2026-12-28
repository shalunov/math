import ResidueChannel1636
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
namespace Residue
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
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}

namespace Box
variable (B' : Box G)

def get (x : Point B'.H) (i : V.obj) := B'.C.get (B'.r.val x) i
theorem df {x : 𝒳 → Point B'.H} {i : 𝒳 → V.obj} (a : DG 𝒞 x) (d : DF 𝒞 i) :
    DG 𝒞 (fun t => B'.get (x t) (i t)) := B'.C.df (B'.r.df a) d
theorem map (x : Point B'.H) : V.Map x.v V.omega G.carrier := by
  rw [←B'.r.inc x];exact B'.C.map _
theorem value (x : Point B'.H) (a : V.mem i V.omega) :
    (B'.get x i).v = V.ev x.v i := by
  rw [get,Cube.get,point_v (B'.C.map _) a,B'.r.inc]
theorem ext {x y : Point B'.H} (e : ∀ i : V.N, B'.get x i.val = B'.get y i.val) :
    x = y := B'.r.inj (B'.C.ext (fun i h => e ⟨i,h⟩))
theorem times (x y : Point B'.H) (a : V.mem i V.omega) :
    B'.get (x*y) i = B'.get x i * B'.get y i := by
  rw [get,B'.r.times,B'.C.times a];rfl
theorem one (a : V.mem i V.omega) : B'.get 1 i = 1 := by
  rw [get,B'.r.toArrow.one,B'.C.one a]
theorem kills (x : Point B'.H) (i : V.N) :
    power (B'.get x i.val) i.next = 1 := B'.r.mem x i
theorem swap : Abelian B'.H := by
  intro x y
  apply B'.r.inj
  rw [B'.r.times,B'.r.times,B'.C.swap]

def pack (φ : V.obj → Point G) :=
  Point.read B'.H (vec V V.omega (fun i => (φ i).v))

theorem packD {φ : 𝒳 → V.obj → Point G}
    (f : ∀ z, InternalFn V (fun i => (φ z i).v))
    (g : DG (bindC (bindC 𝒞)) (fun t => φ t.1.1 t.2)) :
    DG 𝒞 (fun t => B'.pack (φ t)) :=
  DG.read (vectorsDF (φ:=fun t i => (φ t i).v) f g.val)

theorem unpack {φ : V.obj → Point G} (a : InternalFn V (fun i => (φ i).v))
    (h : ∀ n : V.N, power (φ n.val) n.next = 1) (u : V.mem i V.omega) :
    B'.get (B'.pack φ) i = φ i := by
  have m := vector (X:=G.carrier) (I:=V.omega) a (fun _ _ => Point.mem _)
  let x : Point B'.C.H := ⟨_,(B'.C.carrier _).mpr m⟩
  have e (i) (b : V.mem i V.omega) : B'.C.get x i = φ i := by
    apply Point.ext
    rw [Cube.get,point_v (B'.C.map _) b,ev_map (B'.C.map _) b]
    exact Interval.value a b
  have p : Bound B'.C x := by
    intro n
    rw [e _ n.nat]
    exact h n
  change B'.C.get (B'.r.val (Point.read _ x.v)) _ = _
  rw [B'.r.back p,e _ u]
end Box

end Residue
end Interval
end IU1636.Relative
