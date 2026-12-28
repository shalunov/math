import FoldMatrix1636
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

structure Bilinear (G H D : GroupCode V) where
  val : Point G → Point H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {y : 𝒳 → Point H},
    DG 𝒞 x → DG 𝒞 y → DG 𝒞 (fun z => val (x z) (y z))
  left : ∀ x y z, val (x*y) z = val x z * val y z
  right : ∀ x y z, val x (y*z) = val x y * val x z

def Bilinear.Borel (w : Bilinear G H D') (P'' : Presentation V G.carrier)
    (T' : Presentation V H.carrier) (U' : Presentation V D'.carrier) :=
  ∀ {Z A} {x : V.obj → Point G} {y : V.obj → Point H}, Family V Z A →
    Sample P'' Z A x → Sample T' Z A y → Sample U' Z A (fun z => w.val (x z) (y z))

namespace Matrix
variable (m' : Matrix I J G H D') (B' : Sparse.Sum G I) (M' : Sparse.Sum H J)
    (O' : Operator F') (P₁ : Operator E')

def column (y : Point M'.H) (i : V.obj) (x : Point G) := m'.line M' P₁ i x y

theorem columnD (y : Point M'.H) : Coefficients (m'.column M' P₁ y) :=
  fun i x => m'.lineD _ _ i x (DG.const _ _)

theorem column_linear (y : Point M'.H) : Preserves I (m'.column M' P₁ y) :=
  fun _ a x z => m'.line_left M' P₁ a x z y

def tensor : Bilinear B'.H M'.H D' where
  val x y := Fold.apply B' O' (m'.column M' P₁ y) x
  df := by
    intro _ _ _ y p q
    exact O'.df (routeD B' F' (Φ:=fun z => m'.column M' P₁ (y z)) (fun _ => m'.columnD _ _ _) p
      (fun i x => m'.lineD _ _ i x q.up.up))
  left := fun _ _ z => addition _ _ (m'.columnD _ _ z) (m'.column_linear _ _ z) _ _
  right := fun x y z => distribute _ _ (m'.columnD _ _ y) (m'.column_linear _ _ y)
    (m'.columnD _ _ z) (m'.column_linear _ _ z) (m'.columnD _ _ _) (m'.column_linear _ _ _)
    (fun _ a t => m'.line_right _ _ a t _ _) x

theorem entry (a : V.mem i I) (b : V.mem j J) (x : Point G) (y : Point H) :
    (m'.tensor B' M' O' P₁).val (B'.atom i x) (M'.atom j y) = m'.val i j x y := by
  change Fold.apply B' O' (m'.column M' P₁ _) _ = _
  rw [atom _ _ (m'.columnD _ _ _) (m'.column_linear _ _ _) a]
  exact atom M' P₁ (m'.alongD _ _) (m'.linear a _) b y
end Matrix
end Fold
end Interval
end IU1636.Relative
