import FoldEvaluate1636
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
variable {M' : Sparse.Sum H J} {L' : Presentation V J} {S' : Presentation V M'.H.carrier}
variable {U' : Presentation V D'.carrier}
variable {F' : Sparse.Sum D' I} {E' : Sparse.Sum D' J}
variable {O' : Operator F'} {P₁ : Operator E'}
variable {w' : V.obj → Point M'.H}

structure Matrix (I J : V.obj) (G H D : GroupCode V) where
  val : V.obj → V.obj → Point G → Point H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i j : 𝒳 → V.obj} {x : 𝒳 → Point G} {y : 𝒳 → Point H},
    DF 𝒞 i → DF 𝒞 j → DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun z => val (i z) (j z) (x z) (y z))
  left : ∀ i, V.mem i I → ∀ j, V.mem j J → ∀ x y z, val i j (x*y) z = val i j x z * val i j y z
  right : ∀ i, V.mem i I → ∀ j, V.mem j J → ∀ x y z, val i j x (y*z) = val i j x y * val i j x z

namespace Matrix
variable (m' : Matrix I J G H D') (M' : Sparse.Sum H J) (P₁ : Operator E')

def Borel (Q' : Presentation V I) (L' : Presentation V J)
    (P'' : Presentation V G.carrier) (T' : Presentation V H.carrier) (U' : Presentation V D'.carrier) :=
  ∀ {Z A} {i j : V.obj → V.obj} {x : V.obj → Point G} {y : V.obj → Point H},
    Family V Z A → Q'.Plot Z A i → L'.Plot Z A j → Sample P'' Z A x → Sample T' Z A y →
    Sample U' Z A (fun z => m'.val (i z) (j z) (x z) (y z))

def along (i : V.obj) (x : Point G) (j : V.obj) (y : Point H) := m'.val i j x y

def line (i : V.obj) (x : Point G) (y : Point M'.H) :=
  Fold.apply M' P₁ (m'.along i x) y

theorem alongD (i : V.obj) (x : Point G) : Coefficients (m'.along i x) :=
  fun j y => m'.df (DF.const _ _) j (DG.const _ _) y

theorem linear (a : V.mem i I) (x : Point G) : Preserves J (m'.along i x) :=
  fun j b => m'.right i a j b x

theorem lineD {a : 𝒳 → V.obj} {x : 𝒳 → Point G} {y : 𝒳 → Point M'.H}
    (i : DF 𝒞 a) (b : DG 𝒞 x) (c : DG 𝒞 y) :
    DG 𝒞 (fun t => m'.line M' P₁ (a t) (x t) (y t)) :=
  P₁.df (routeD M' E' (Φ:=fun z => m'.along (a z) (x z)) (fun _ => m'.alongD _ _) c
    (fun j v => m'.df i.up.up j b.up.up v))

theorem line_left (a : V.mem i I) (x z : Point G) (y : Point M'.H) :
    m'.line M' P₁ i (x*z) y = m'.line M' P₁ i x y * m'.line M' P₁ i z y :=
  distribute M' P₁ (m'.alongD _ _) (m'.linear a _) (m'.alongD _ _) (m'.linear a _)
    (m'.alongD _ _) (m'.linear a _) (fun _ b _ => m'.left _ a _ b _ _ _) y

theorem line_right (a : V.mem i I) (x : Point G) (y z : Point M'.H) :
    m'.line M' P₁ i x (y*z) = m'.line M' P₁ i x y * m'.line M' P₁ i x z :=
  addition M' P₁ (m'.alongD _ _) (m'.linear a _) y z
end Matrix
end Fold
end Interval
end IU1636.Relative
