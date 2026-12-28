import NormalizedCoordinates1636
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
namespace Normalized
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}
variable {N' : Sparse.Sum H I} {QI : Presentation V I}
  {PB : Presentation V B'.H.carrier} {PN : Presentation V N'.H.carrier}
variable {f : Point G → Point H}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I}
  {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}

theorem discrete (u : V.AtMost G.carrier V.omega) (d : Internal f) : Regular P₁ P₂ f := by
  intro Z A x a b
  have k := Palette.discrete (β:=fun t => (f (Point.read G t)).v) u a b
    (fun t => (d (DG.read t)).val) (fun _ _ => Point.mem _) P₂
  simpa only [Sample,Point.read_v] using k

variable (R : Resolution.Cover V)

def rem (x : Point R.F) := (R.reduce 1)⁻¹ * R.reduce x

theorem remD : Internal (rem R) := fun h => (DG.const _ _).mul (R.reduceD h)

theorem unit : rem R 1 = 1 := inv_mul_cancel _

theorem slide (x : Point R.F) (k : Point R.K) :
    rem R (x * R.r.val k) = rem R x * k := by
  unfold rem
  rw [mul_assoc]
  apply congrArg ((R.reduce 1)⁻¹ * ·)
  apply R.r.inj
  apply mul_right_cancel (b:=R.q.sectionAt (R.q.val x))
  have e := R.reduce_eq (x * R.r.val k)
  rw [R.q.times,R.back,mul_one] at e
  rw [e,R.r.times,mul_assoc,R.swap (R.r.val k),←mul_assoc,R.reduce_eq]

variable {R : Resolution.Cover V}
variable (B : Sparse.Sum R.F I) (N : Sparse.Sum R.K I)

def inc := along N B R.r.toArrow
def cut := route B N (fun _ => rem R)

theorem cutD : Internal (cut B N) := route_internal _ _ (remD R)

theorem cut_slide (x : Point B.H) (k : Point N.H) :
    cut B N (x * (inc B N).val k) = cut B N x * k := by
  apply N.ext
  intro i h
  unfold cut inc
  change N.get (route B N _ (x * route N B (fun _ => R.r.val) k)) i = _
  rw [N.times h,coord _ _ (remD R) (unit R) _ h,coord _ _ (remD R) (unit R) _ h,
    B.times h,coord _ _ R.r.df R.r.toArrow.one _ h,slide]

variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I} {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}
variable {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
theorem cut_plot (a : Layout QI P₅ R.F.id PB') (b : Layout QI P₆ R.K.id PN') :
    Regular PB' PN' (cut _ _) :=
  route_plot (B':=B) (N':=N) a b (remD R) (unit R) (discrete R.small (remD R))

theorem inc_plot (a : Layout QI P₅ R.F.id PB') (b : Layout QI P₆ R.K.id PN') :
    Regular PN' PB' (inc _ _).val :=
  route_plot (B':=N) (N':=B) b a R.r.df R.r.toArrow.one (discrete R.count R.r.df)
end Normalized
end Interval
end IU1636.Relative
