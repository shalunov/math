import SpreadLetters1636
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

structure DualChart (Y : Dual G H) (P : Presentation V G.carrier) (Q : Presentation V H.carrier)
    (R : Presentation V Y.H.carrier) : Prop where
  law : Law R
  borel : Y.eval.Borel R P Q
  test : ∀ {Z A} {x : V.obj → Point Y.H}, InternalFn V (fun t => (x t).v) →
    (∀ y, Sample Q Z A (fun t => Y.eval.val (x t) y)) → Sample R Z A x

theorem dual_chart (Y : Dual G H) (P : Presentation V G.carrier)
    (s : V.AtMost G.carrier V.omega) (l : Law P₂) :
    ∃ R : Presentation V Y.H.carrier, DualChart Y P P₂ R := by
  obtain ⟨Q,u,e⟩ := TorsionPairs.induced (Palette.array_law Y.E s l)
    (OneCircle.measurable Y s l) Y.r
  refine ⟨Q,u,?_,?_⟩
  · intro Z A x y a m n
    have t := e.mp m
    have r := Palette.switch (δ:=fun i z => V.ev (Y.r.val (x z)).v i) a s n
      (fun i z => (t.1 z).ev i) (fun _ b => P₂.project _ _ a t b)
    exact Law.read r
  intro Z A x h k
  apply e.mpr
  have d : InternalFn V (fun t => (Y.r.val (x t)).v) := by
    intro _ _ _ z
    simpa only [Y.r.inc] using h z
  apply P₂.assemble _ Y.E.carrier d (fun _ _ => Y.E.map _)
  intro i b
  exact plot_congr _ (k ⟨i,b⟩) (fun t => (d t).ev (DF.const _ _))
    (fun _ _ => point_v (Y.E.map _) b)

end Spread
end Interval
end IU1636.Relative
