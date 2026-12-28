import SpreadSections1636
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

variable (S : Base F) (E : Cover V) (Y : Dual E.K S.H) (T : Sections S E)

def restrict (x : Point S.L.H) : Arrow E.K S.H where
  val y := Point.read S.H ((T.T.hom x).val (E.r.val y)).v
  df a := DG.read ((T.T.hom x).df (E.r.df a)).val
  times y z := by
    apply S.r.inj
    rw [S.r.times,S.r.back (T.kernel _ _),S.r.back (T.kernel _ _),S.r.back (T.kernel _ _),
      E.r.times,(T.T.hom x).times]

theorem letters : ∃ f : Point S.L.H → Point Y.H,
    Internal f ∧ ∀ x y, S.r.val (Y.eval.val (f x) y) = (T.T.hom x).val (E.r.val y) := by
  obtain ⟨_,d⟩ := V.defineRel S.L.H.carrier Y.H.carrier
    (fun x y => ∀ z : Point E.K, S.r.val (Y.eval.val (Point.read Y.H y) z) =
      (T.T.hom (Point.read S.L.H x)).val (E.r.val z))
    (IU16410.DP.allG (IU16410.DP.eqG
      (S.r.df (Y.eval.df (DG.read DF.here1) (DG.read (DF.here _))))
      (T.T.df (DG.read DF.here1.up) (E.r.df (DG.read (DF.here _))))))
  obtain ⟨f,m,e⟩ := select d (fun x _ => by
    obtain ⟨a,h⟩ := Y.chars (restrict S E T (Point.read S.L.H x))
    refine ⟨_,a.mem,fun z => ?_⟩
    rw [Point.read_v,h]
    exact S.r.back (T.kernel _ _))
  refine ⟨fun x => Point.read Y.H (V.ev f x.v),fun x => DG.read ((DF.const _ _).ev x.val),?_⟩
  intro x y
  dsimp only
  rw [ev_map m x.mem]
  simpa only [Point.read_v] using e _ x.mem y

end Spread
end Interval
end IU1636.Relative
