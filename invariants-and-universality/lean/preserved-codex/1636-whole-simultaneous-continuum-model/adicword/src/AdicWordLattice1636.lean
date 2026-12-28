import AdicWordFold1636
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
namespace AdicWord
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
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}

structure Lattice (L : Rational.Line V) (P : Presentation V I) where
  Z : Integers V
  int : Sparse.Sum Z.G I
  p : Presentation V Z.G.carrier
  n : Presentation V int.H.carrier
  low : Layout P p Z.G.id n
  rat : Sparse.Sum L.H I
  q : Presentation V L.H.carrier
  m : Presentation V rat.H.carrier
  high : Layout P q L.H.id m
  atom : ∀ {Z A} {α : V.obj → V.obj} {u : V.obj → Point L.H}, Family V Z A →
    P.Plot Z A α → Sample q Z A u → Sample m Z A (fun t => rat.atom (α t) (u t))
  inc : Arrow int.H rat.H
  axis : ∀ i, inc.val (int.atom i Z.gen) = rat.atom i L.mark
  regular : Regular n m inc.val
  cut : Point rat.H → Point int.H
  df : Internal cut
  back : ∀ x, cut (inc.val x) = x
  measurable : Regular m n cut

theorem lattice (L : Rational.Line V) (P : Presentation V I) : Nonempty (Lattice L P) := by
  obtain ⟨Z⟩ := Resolution.integers V
  obtain ⟨e⟩ := inclusion Z L
  obtain ⟨p⟩ := Palette.present Z.count Z.G.unit_mem
  obtain ⟨q⟩ := Palette.present L.count L.H.unit_mem
  obtain ⟨B,n,_,l,_⟩ := standard_sum P Z.swap (Palette.law Z.count p)
  obtain ⟨C,m,_,h,_,_,a⟩ := standard_sum P L.swap (Palette.law L.count q)
  refine ⟨⟨Z,B,p,n,l,C,q,m,h,fun t u w => a t u w,
    Normalized.along B C e.r,?_,?_,route C B (fun _ => e.cut),
    fun t => Normalized.route_internal _ _ e.df t,?_,?_⟩⟩
  · intro i
    rw [Normalized.along_at,e.mark]
  · intro _ _ _ t u
    exact Normalized.route_plot (B':=B) (N':=C) l h e.r.df e.r.one
      (Normalized.discrete Z.count e.r.df) t u
  · intro x
    apply B.ext
    intro i v
    change B.get (route C B _ (route B C _ x)) i = _
    rw [Normalized.coord _ _ e.df e.one _ v,Normalized.coord _ _ e.r.df e.r.one _ v,e.inverse]
  intro _ _ _ t u
  exact Normalized.route_plot (B':=C) (N':=B) h l e.df e.one
    (Normalized.discrete L.count e.df) t u

namespace Lattice
variable (T : Lattice L' P)
theorem integers : Law T.n := T.low.law T.int (Palette.law T.Z.count T.p)
theorem rationals : Law T.m := T.high.law T.rat (Palette.law L'.count T.q)
end Lattice

end AdicWord
end Interval
end IU1636.Relative
