import AdicRootInterpolation1636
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
variable (p : Probe F E) (L : Completion F P₁) (w : Bilinear H E.K L.H)

theorem borel {P : Presentation V E.K.carrier} (Q : Presentation V E.F.carrier)
    (g : Abelian G) (b : w.Borel P₂ P L.Q) : (p.extend L w g).Borel P₂ Q L.Q := by
  intro Z A x y a h k
  refine L.limit_plot (φ:=fun t => p.seq L w (x t) (y t)) a (fun _ => p.seqD L w _ _)
    (fun t i => L.df (w.df (h.dg t) (p.df i (k.dg t))) i)
    (fun _ => p.compatible L w g _ _) ?_
  intro i
  have u : Internal (p.val i) := fun t => p.df (DN.const _ _) t
  exact L.plot a (b a h (Normalized.discrete E.small u a k)) i

theorem unique (g : Abelian G) (x : Point H) (f : Arrow E.F L.H)
    (h : ∀ y, f.val (E.r.val y) = w.val x y) (y : Point E.F) :
    (p.extend L w g).val x y = f.val y := by
  apply L.ext
  intro i
  have a : Cong (F.val i) (f.val y) (w.val x (p.val i y)) := by
    rw [←h]
    apply Cong.map
    obtain ⟨z,e⟩ := p.spec i y
    exact ⟨z,by rw [show y * (E.r.val (p.val i y))⁻¹ = power z (F.val i) from
      (congrArg (fun t => t * (E.r.val (p.val i y))⁻¹) e).trans
        (by rw [E.swap (E.r.val _),mul_inv_cancel_right])]⟩
  exact Cong.trans g (p.reduced L w g x y i) (AdicForms.carry (L:=L) g a.symm)
end Probe

def included (S : Base F) (Y : Dual E.K S.H) : Bilinear Y.H E.K S.L.H where
  val x y := S.r.val (Y.eval.val x y)
  df a b := S.r.df (Y.eval.df a b)
  left x y z := by rw [Y.eval.left,S.r.times]
  right x y z := by rw [Y.eval.right,S.r.times]

theorem interpolate (S : Base F) (E : Cover V) (Y : Dual E.K S.H)
    {P : Presentation V E.K.carrier} (Q : Presentation V E.F.carrier)
    {R : Presentation V Y.H.carrier} (b : Y.eval.Borel R P S.U) :
    ∃ w : Bilinear Y.H E.F S.L.H, w.Borel R Q S.L.Q ∧
      (∀ x y, w.val x (E.r.val y) = S.r.val (Y.eval.val x y)) ∧
      ∀ (x : Point Y.H) (f : Arrow E.F S.L.H),
        (∀ y, f.val (E.r.val y) = S.r.val (Y.eval.val x y)) → ∀ y, w.val x y = f.val y := by
  obtain ⟨p⟩ := probe F E
  have u : (included S Y).Borel R P S.L.Q := fun a i j => S.induced.mp (b a i j)
  exact ⟨p.extend S.L (included S Y) S.B.abelian,p.borel S.L _ Q S.B.abelian u,
    p.agree S.L _ S.B.abelian,p.unique S.L (included S Y) S.B.abelian⟩

end AdicRoot
end Interval
end IU1636.Relative
