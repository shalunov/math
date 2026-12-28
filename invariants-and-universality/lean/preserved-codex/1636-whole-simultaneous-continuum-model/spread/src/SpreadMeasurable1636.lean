import SpreadParameters1636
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

variable (U : Integers V) (B : Sparse.Sum U.G I)
variable (T : FamilyHom G B.H D)
variable (l : Law R)
variable (axes : ∀ i, V.mem i I → Regular P₁ R (fun x => (T.hom x).val (B.atom i U.gen)))
include l axes

theorem on_letter (i : V.obj) (h : V.mem i I) (y : Point U.G) :
    Regular P₁ R (fun x => (T.hom x).val (B.atom i y)) := by
  obtain ⟨j,k,w⟩ := U.spans y
  have r (x : Point G) : (T.hom x).val (B.atom i y) =
      (delta ((T.hom x).val (B.atom i U.gen)) j k)⁻¹ := by
    let q := Summands.compose (B.axis i) (T.hom x)
    have t := congrArg q.val w
    simp only [delta,q.times,q.pow,q.inverse,q.one] at t
    exact eq_inv_of_mul_eq_one_left t
  intro Z A x a b
  simp only [r]
  have m := axes i h a b
  exact l.inv a (l.mul a (powers_measurable l a m j) (l.inv a (powers_measurable l a m k)))

theorem on_word (y : Point B.H) : Regular P₁ R (fun x => (T.hom x).val y) := by
  intro Z A x a b
  let K (y : Point B.H) := Signal V Z A R.K (fun t => R.put ((T.hom (x t)).val y).v)
  have u (z) (h : K z) : Sample R Z A (fun t => (T.hom (x t)).val z) :=
    ⟨fun t => (T.df (b.dg t) (DG.const _ z)).val,fun _ _ => Point.mem _,h⟩
  apply u
  refine Fold.generate B (R:=K) ?_ ?_ ?_ (B.bound y) y (fun _ h => h)
  · intro _ _ _ j
    exact Fold.signalD Z A R.K (R.encode (T.df (b.dg (DF.here _)) j.up.up.up).val)
  · unfold K
    simp only [Arrow.one]
    exact (R.const a D.unit_mem).2.2
  intro i h z k v
  unfold K
  simp only [Arrow.times]
  have hi : V.mem i I := (Fold.bound_sub B y) _ h
  exact (l.mul a (u z k) (on_letter U B T l axes i hi v a b)).2.2

end Spread
end Interval
end IU1636.Relative
