import PaletteRelabel1636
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
namespace Palette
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
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}
variable {m' : Matrix I J G H D'} {M' : Matrix (Tag V) (Tag V) G H D'}
open Cyclic
variable {B' : Sparse.Sum G I} {C' : Sparse.Sum H I} 
variable {B₁ : Sparse.Sum G J} {C₁ : Sparse.Sum H J}
variable {B₂ : Sparse.Sum G (Tag V)} {C₂ : Sparse.Sum H (Tag V)}

def pull {G₁ H₁ : GroupCode V} (w : Bilinear G₁ H₁ D') (q : Arrow B'.H G₁) (r : Arrow C'.H H₁) :
    Bilinear B'.H C'.H D' where
  val x y := w.val (q.val x) (r.val y)
  df := fun x y => w.df (q.df x) (r.df y)
  left := fun _ _ _ => by rw [q.times,w.left]
  right := fun _ _ _ => by rw [r.times,w.right]

def slice (B : Sparse.Sum G I) (C : Sparse.Sum H I) (w : Bilinear B.H C.H D') :
    Matrix I I G H D' where
  val i j x y := w.val (B.atom i x) (C.atom j y)
  df := fun i j x y => w.df (B.atomD i x) (C.atomD j y)
  left := fun _ _ _ _ _ _ _ => by rw [B.atom_mul,w.left]
  right := fun _ _ _ _ _ _ _ => by rw [C.atom_mul,w.right]

theorem same (B : Sparse.Sum G I) (C : Sparse.Sum H I) (v w : Bilinear B.H C.H D')
    (e : ∀ i, V.mem i I → ∀ j, V.mem j I → ∀ x y,
      v.val (B.atom i x) (C.atom j y) = w.val (B.atom i x) (C.atom j y))
    (x : Point B.H) (y : Point C.H) : v.val x y = w.val x y := by
  let a (t : Bilinear B.H C.H D') : Arrow B.H D' :=
    ⟨fun z => t.val z y,fun h => t.df h (DG.const _ _),fun _ _ => t.left _ _ _⟩
  apply Fold.unique (B':=B) (q:=a v) (r:=a w) _ x
  intro i h u
  let b (t : Bilinear B.H C.H D') : Arrow C.H D' :=
    ⟨fun z => t.val (B.atom i u) z,fun g => t.df (DG.const _ _) g,t.right _⟩
  exact Fold.unique (B':=C) (q:=b v) (r:=b w) (fun _ g z => e i h _ g u z) y
end Palette
end Interval
end IU1636.Relative
