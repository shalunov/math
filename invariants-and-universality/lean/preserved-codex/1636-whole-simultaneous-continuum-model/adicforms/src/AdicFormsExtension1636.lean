import AdicFormsReductions1636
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

variable (L : Completion F P₁) (M : Completion F P₂) (N : Completion F R)
variable (w : Bilinear G H N.H)

theorem product (d : Abelian D) (x u : Point L.H) (y v : Point M.H) (i : V.N) :
    Cong (F.val i) (N.val (w.val (L.val x i) (M.val y i) * w.val (L.val u i) (M.val v i)) i)
      (N.val (eval L M N w x y * eval L M N w u v) i) := by
  have h := Cong.times d (reduced L M N w d x y i) (reduced L M N w d u v i)
  exact Cong.trans d (N.times _ _ _) (Cong.trans d h.symm (N.times _ _ _).symm)

def extend (d : Abelian D) : Bilinear L.H M.H N.H where
  val := eval L M N w
  df := by
    intro _ _ α β x y
    exact N.limitD (φ:=fun z => row L M N w (α z) (β z))
      (fun z => rowD L M N w _ _) (fun i => N.df (w.df
        (L.df x.up.up i) (M.df y.up.up i)) i)
  left := by
    intro x u y
    apply N.ext
    intro i
    have a := Cong.map (Residue.left w (M.val y i)) (L.times x u i)
    change Cong _ (w.val _ _) (w.val _ _) at a
    rw [w.left] at a
    exact Cong.trans d (reduced L M N w d _ _ i)
      (Cong.trans d (carry (L:=N) d a) (product L M N w d x u y y i))
  right := by
    intro x y v
    apply N.ext
    intro i
    have a := Cong.map (Residue.right w (L.val x i)) (M.times y v i)
    change Cong _ (w.val _ _) (w.val _ _) at a
    rw [w.right] at a
    exact Cong.trans d (reduced L M N w d _ _ i)
      (Cong.trans d (carry (L:=N) d a) (product L M N w d x x y v i))

theorem borel (d : Abelian D) (b : w.Borel P₁ P₂ N.Q) :
    (extend L M N w d).Borel L.Q M.Q N.Q := by
  intro Z A x y a e f
  exact N.limit_plot (φ:=fun t => row L M N w (x t) (y t)) a (fun _ => rowD L M N w _ _)
    (fun t i => N.df (w.df (L.df (e.dg t) i) (M.df (f.dg t) i)) i)
    (fun _ => coherent L M N w d _ _)
    (fun i => N.plot a (b a (L.plot a e i) (M.plot a f i)) i)

end AdicForms
end Interval
end IU1636.Relative
