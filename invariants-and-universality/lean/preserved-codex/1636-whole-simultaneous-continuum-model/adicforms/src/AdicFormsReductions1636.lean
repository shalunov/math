import AdicCoordinates1636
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
namespace AdicForms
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
  {L : Completion F P₁} {M : Completion F P₂} {N : Completion F R}
  {v : Bilinear G H N.H} {x₁ x₂ : Point L.H} {y₁ y₂ : Point M.H}

theorem carry (g : Abelian G) {x y : Point L.H} {i : V.N} (h : Cong (F.val i) x y) :
    Cong (F.val i) (L.val x i) (L.val y i) := by
  obtain ⟨z,e⟩ := h
  have a := L.times (power z (F.val i)) y i
  rw [e,inv_mul_cancel_right,←e] at a
  exact Cong.trans g a (Cong.trans g (Cong.times g (L.pow z (F.val i) i) (Cong.refl _ _))
    (Cong.shift _ _ _))

theorem preserve {x x' : Point G} {y y' : Point H}
    (w : Bilinear G H D) (b : Abelian D) (a : Cong n x x') (c : Cong n y y') :
    Cong n (w.val x y) (w.val x' y') :=
  Cong.trans b (Cong.map (Residue.left w y) a) (Cong.map (Residue.right w x') c)

variable (L : Completion F P₁) (M : Completion F P₂) (N : Completion F R)
variable (w : Bilinear G H N.H)

def row (x : Point L.H) (y : Point M.H) (i : V.N) :=
  N.val (w.val (L.val x i) (M.val y i)) i

theorem rowD (x : Point L.H) (y : Point M.H) : SequenceD (row L M N w x y) :=
  fun i => N.df (w.df (L.df (DG.const _ _) i) (M.df (DG.const _ _) i)) i

theorem coherent (d : Abelian D) (x : Point L.H) (y : Point M.H) :
    Coherent F (row L M N w x y) := by
  intro i
  have e := preserve w N.swap (L.coherent x i) (M.coherent y i)
  exact Cong.trans d (carry (L:=N) (i:=i) d e) (N.coherent (w.val (L.val x i.next) (M.val y i.next)) i)

def eval (x : Point L.H) (y : Point M.H) := N.limit (row L M N w x y)

theorem reduced (d : Abelian D) (x : Point L.H) (y : Point M.H) (i : V.N) :
    Cong (F.val i) (N.val (eval L M N w x y) i) (row L M N w x y i) :=
  N.reduction (rowD L M N w x y) (coherent L M N w d x y) i

end AdicForms
end Interval
end IU1636.Relative
