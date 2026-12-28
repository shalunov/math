import FoldMeasure1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}
variable {N' : Sparse.Sum H I} {W' : Presentation V N'.H.carrier} {T' : Presentation V H.carrier}
variable {φ ψ' : V.obj → Point G → Point H}

def Coefficients (φ : V.obj → Point G → Point H) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a : 𝒳 → V.obj} {b : 𝒳 → Point G}, DF 𝒞 a → DG 𝒞 b →
    DG 𝒞 (fun z => φ (a z) (b z))

def Preserves (I : V.obj) (φ : V.obj → Point G → Point H) :=
  ∀ i, V.mem i I → ∀ x y, φ i (x*y) = φ i x * φ i y

theorem neutral (p : Preserves I φ) (a : V.mem i I) : φ i 1 = 1 := by
  apply mul_left_cancel (a:=φ i 1)
  rw [←p _ a,one_mul,mul_one]

variable (B' : Sparse.Sum G I) (N' : Sparse.Sum H I)
def route (φ : V.obj → Point G → Point H) (x : Point B'.H) : Point N'.H :=
  Point.read N'.H (vec V I (fun i => (φ i (B'.get x i)).v))

theorem route_entry (d : Coefficients φ) (x : Point B'.H) :
    InternalFn V (fun i => (φ i (B'.get x i)).v) :=
  fun i => (d i (B'.df (DG.const _ _) i)).val

theorem routeD {Φ : 𝒳 → V.obj → Point G → Point H} {v : 𝒳 → Point B'.H}
    (d : ∀ z, Coefficients (Φ z)) (a : DG 𝒞 v)
    (k : ∀ {i : (𝒳 × V.obj) × V.obj → V.obj} {w : (𝒳 × V.obj) × V.obj → Point G},
      DF (bindC (bindC 𝒞)) i → DG (bindC (bindC 𝒞)) w →
        DG (bindC (bindC 𝒞)) (fun z => Φ z.1.1 (i z) (w z))) :
    DG 𝒞 (fun z => route B' N' (Φ z) (v z)) :=
  DG.read (vectorsDF (φ:=fun z i => (Φ z i (B'.get (v z) i)).v) (fun z => route_entry _ (d z) _)
    (k (DF.here _) (B'.df a.up.up (DF.here _))).val)

theorem route_get (d : Coefficients φ) (p : Preserves I φ) (x : Point B'.H) (b : V.mem i I) :
    N'.get (route B' N' φ x) i = φ i (B'.get x i) := by
  let v := vec V I (fun i => (φ i (B'.get x i)).v)
  have m : V.Map v I H.carrier := vector (route_entry _ d _) (fun _ _ => Point.mem _)
  have e (j) (h : V.mem j I) : V.ev v j = (φ j (B'.get x j)).v :=
    (ev_map m h).trans (value (route_entry _ d _) h)
  have l : V.mem v N'.H.carrier := by
    apply (N'.carrier _).mpr
    refine ⟨m,finite_sub ?_ (B'.bound x)⟩
    intro j h
    obtain ⟨u,n⟩ := support_iff.mp h
    by_contra k
    rw [e _ u,ext _ _ (fun _ t => t) u k,neutral p u] at n
    exact n rfl
  let z : Point N'.H := ⟨v,l⟩
  have t : route B' N' φ x = z := Point.read_v z
  apply Point.ext
  rw [t,N'.at_val b]
  exact e _ b
end Fold
end Interval
end IU1636.Relative
