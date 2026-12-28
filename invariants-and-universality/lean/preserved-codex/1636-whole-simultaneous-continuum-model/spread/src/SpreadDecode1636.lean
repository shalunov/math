import SpreadFraction1636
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
namespace Spread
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
open Resolution (Integers)
open Heisenberg (powers_measurable)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {Q : Cosets.Quot (Tor (G:=G)) H}

variable (L : Rational.Line V) (S : Base F)
  (s : AdicRoot.Stages S.L S.d) (m : Fraction L)

def decode (x : Point S.L.H) (y : Point L.H) :=
  s.lift (delta x (m.i y) (m.j y))⁻¹ (m.n y)

theorem decodeD {x : 𝒳 → Point S.L.H} {y : 𝒳 → Point L.H}
    (a : DG 𝒞 x) (b : DG 𝒞 y) : DG 𝒞 (fun t => decode L S s m (x t) (y t)) :=
  s.liftD ((internal_power a (m.df b).2.1).mul (internal_power a (m.df b).2.2).inv).inv
    (m.df b).1

theorem decode_plot (y : Point L.H) : Regular S.L.Q S.L.Q (fun x => decode L S s m x y) := by
  intro Z A x a h
  exact s.lift_plot _ a (S.L.law.inv a (S.L.law.mul a (powers_measurable S.L.law a h _)
    (S.L.law.inv a (powers_measurable S.L.law a h _))))

theorem decode_eq (x : Point S.L.H) (q : Cosets.Quot (Tor (G:=S.L.H)) H) (h : Abelian H)
    (c : Clear H) (p : Arrow L.H H) (e : p.val L.mark = q.val x) (y : Point L.H) :
    q.val (decode L S s m x y) = p.val y := by
  have a := congrArg p.val (m.eq y)
  simp only [delta,p.times,p.pow,p.inverse,p.one,e] at a
  have t := (q.eq_iff _ _).mpr (s.torsion S.finite_letters
    (delta x (m.i y) (m.j y))⁻¹ (m.pos y))
  apply Rational.cancel h c (m.pos y)
  unfold decode
  rw [←q.toArrow.pow,←t,q.toArrow.inverse,delta,q.times,q.toArrow.pow,
    q.toArrow.inverse,q.toArrow.pow]
  exact (eq_inv_of_mul_eq_one_left a).symm

end Spread
end Interval
end IU1636.Relative
