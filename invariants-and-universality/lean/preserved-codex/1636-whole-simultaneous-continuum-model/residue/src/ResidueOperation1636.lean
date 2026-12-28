import ResidueDomain1636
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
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
theorem inverse (x : Point B'.H) (a : V.mem i V.omega) :
    B'.get x⁻¹ i = (B'.get x i)⁻¹ := by
  rw [get,B'.r.toArrow.inverse,B'.C.inverse a];rfl

theorem law (l : Law P₁) : Law (B'.chart l) := by
  constructor
  · intro Z A x y a b c
    apply B'.write l (fun t => ((b.dg t).mul (c.dg t)).val)
    intro i u
    simp only [B'.times _ _ u]
    exact l.mul a (B'.read l a b u) (B'.read l a c u)
  intro Z A x a b
  apply B'.write l (fun t => (b.dg t).inv.val)
  intro i u
  simp only [B'.inverse _ u]
  exact l.inv a (B'.read l a b u)
end Box

variable (B' : Box G) (E' : Box D) (w : Bilinear G G D)

def along (x y : Point B'.H) (i : V.obj) := w.val (B'.get x i) (B'.get y i)

theorem alongD (x y : Point B'.H) : InternalFn V (fun i => (along B' w x y i).v) :=
  fun i => (w.df (B'.df (DG.const _ _) i) (B'.df (DG.const _ _) i)).val

theorem along_order (x y : Point B'.H) (n : V.N) :
    power (along B' w x y n.val) n.next = 1 := by
  let q := left w (B'.get y n.val)
  exact (q.pow _ _).symm.trans ((congrArg q.val (B'.kills x n)).trans q.one)

def action (x y : Point B'.H) := E'.pack (along B' w x y)

theorem act (x y : Point B'.H) (a : V.mem i V.omega) :
    E'.get (action B' E' w x y) i = w.val (B'.get x i) (B'.get y i) :=
  E'.unpack (alongD B' w x y) (along_order B' w x y) a

def tensor : Bilinear B'.H B'.H E'.H where
  val := action B' E' w
  df := fun {𝒳 𝒞 x y} u v => E'.packD (φ:=fun t => along B' w (x t) (y t))
    (fun _ => alongD B' w _ _) (w.df (B'.df u.up.up (DF.here _)) (B'.df v.up.up (DF.here _)))
  left x y z := by
    apply E'.ext
    intro i
    rw [E'.times _ _ i.nat,act _ _ _ _ _ i.nat,act _ _ _ _ _ i.nat,act _ _ _ _ _ i.nat,
      B'.times _ _ i.nat,w.left]
  right x y z := by
    apply E'.ext
    intro i
    rw [E'.times _ _ i.nat,act _ _ _ _ _ i.nat,act _ _ _ _ _ i.nat,act _ _ _ _ _ i.nat,
      B'.times _ _ i.nat,w.right]

theorem borel (a : Law P₁) (d : Law R) (h : w.Borel P₁ P₁ R) :
    (tensor B' E' w).Borel (B'.chart a) (B'.chart a) (E'.chart d) := by
  intro Z A x y t u v
  apply E'.write d (fun l => ((tensor B' E' w).df (u.dg l) (v.dg l)).val)
  intro i p
  simp only [tensor,act _ _ _ _ _ p]
  exact h t (B'.read a t u p) (B'.read a t v p)

end Residue
end Interval
end IU1636.Relative
