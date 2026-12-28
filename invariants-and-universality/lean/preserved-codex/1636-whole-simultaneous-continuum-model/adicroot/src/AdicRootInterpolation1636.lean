import AdicRootProbe1636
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
namespace AdicRoot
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
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)
open AdicTor (depth depthD enough later divides)
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}

namespace Probe
variable (p : Probe F E) (L : Completion F P₁)
variable (w : Bilinear H E.K L.H)

def seq (x : Point H) (y : Point E.F) (i : V.N) := L.val (w.val x (p.val i y)) i

theorem seqD (x : Point H) (y : Point E.F) : SequenceD (p.seq L w x y) :=
  fun i => L.df (w.df (DG.const _ x) (p.df i (DG.const _ y))) i

theorem compatible (g : Abelian G) (x : Point H) (y : Point E.F) :
    Coherent F (p.seq L w x y) := by
  intro i
  have u := Cong.map (Residue.right w x) (p.coherent y i)
  exact Cong.trans g (AdicForms.carry (L:=L) g u)
    (L.coherent (w.val x (p.val i.next y)) i)

def result (x : Point H) (y : Point E.F) := L.limit (p.seq L w x y)

theorem reduced (g : Abelian G) (x : Point H) (y : Point E.F) (i : V.N) :
    Cong (F.val i) (L.val (p.result L w x y) i) (L.val (w.val x (p.val i y)) i) :=
  L.reduction (p.seqD L w x y) (p.compatible L w g x y) i

theorem mul (g : Abelian G) (x u : Point H) (y v : Point E.F) (i : V.N) :
    Cong (F.val i) (L.val (w.val x (p.val i y) * w.val u (p.val i v)) i)
      (L.val (p.result L w x y * p.result L w u v) i) :=
  Cong.trans g (L.times _ _ _) (Cong.trans g
    (Cong.times g (p.reduced L w g x y i) (p.reduced L w g u v i)).symm (L.times _ _ _).symm)

def extend (g : Abelian G) : Bilinear H E.F L.H where
  val := p.result L w
  df := by
    intro _ _ α β x y
    exact L.limitD (φ:=fun t => p.seq L w (α t) (β t))
      (fun t => p.seqD L w _ _) (fun i => L.df (w.df x.up.up (p.df i y.up.up)) i)
  left := by
    intro x y z
    apply L.ext
    intro i
    have a := p.reduced L w g (x*y) z i
    rw [w.left] at a
    exact Cong.trans g a (p.mul L w g x y z z i)
  right := by
    intro x y z
    apply L.ext
    intro i
    have a := Cong.map (Residue.right w x) (p.times y z i)
    change Cong _ (w.val x _) (w.val x _) at a
    rw [w.right] at a
    exact Cong.trans g (p.reduced L w g x (y*z) i)
      (Cong.trans g (AdicForms.carry (L:=L) g a) (p.mul L w g x x y z i))

theorem agree (g : Abelian G) (x : Point H) (y : Point E.K) :
    (p.extend L w g).val x (E.r.val y) = w.val x y := by
  apply L.ext
  intro i
  exact Cong.trans g (p.reduced L w g x _ i)
    (AdicForms.carry (L:=L) g (Cong.map (Residue.right w x) (p.back y i)))
end Probe

end AdicRoot
end Interval
end IU1636.Relative
