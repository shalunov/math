import FoldRouting1636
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

variable (B' : Sparse.Sum G I) (o' : Operator N')

def apply (φ : V.obj → Point G → Point H) (x : Point B'.H) :=
  o'.val (route B' N' φ x)

theorem atom (d : Coefficients φ) (p : Preserves I φ) (b : V.mem i I) (x : Point G) :
    apply B' o' φ (B'.atom i x) = φ i x := by
  have h : route B' N' φ (B'.atom i x) = N'.atom i (φ i x) := by
    apply N'.ext
    intro j a
    rw [route_get _ _ d p _ a,B'.at_atom _ _ a,N'.at_atom _ _ a]
    split
    · subst j;rfl
    exact neutral p a
  rw [apply,h,o'.atom _ b]

theorem addition (d : Coefficients φ) (p : Preserves I φ) (x y : Point B'.H) :
    apply B' o' φ (x*y) = apply B' o' φ x * apply B' o' φ y := by
  simp only [apply,←o'.times]
  apply congrArg o'.val
  apply N'.ext
  intro j a
  rw [N'.times a,route_get _ _ d p _ a,route_get _ _ d p _ a,route_get _ _ d p _ a,
    B'.times a,p _ a]

theorem distribute {χ : V.obj → Point G → Point H}
    (d : Coefficients φ) (p : Preserves I φ)
    (e : Coefficients ψ') (s : Preserves I ψ')
    (k : Coefficients χ) (l : Preserves I χ)
    (h : ∀ i, V.mem i I → ∀ x, χ i x = φ i x * ψ' i x) (x : Point B'.H) :
    apply B' o' χ x = apply B' o' φ x * apply B' o' ψ' x := by
  simp only [apply,←o'.times]
  apply congrArg o'.val
  apply N'.ext
  intro j a
  rw [N'.times a,route_get _ _ k l _ a,route_get _ _ d p _ a,route_get _ _ e s _ a,h _ a]

def lift (d : Coefficients φ) (p : Preserves I φ) : Arrow B'.H H where
  val := apply B' o' φ
  df := fun t => o'.df (routeD B' N' (Φ:=fun _ => φ) (fun _ => d) t (fun i x => d i x))
  times := addition _ _ d p
end Fold
end Interval
end IU1636.Relative
