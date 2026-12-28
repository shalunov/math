import AdicWordRecords1636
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

def StandardWords (L : Rational.Line V) (s : Assignment P P₁) :=
  ∃ (M : CompatibleWords L s) (c : Section s) (r : Realization (G:=M.H) M.Q),
    Discrete.StandardAbelian V.toSets r.R r.M (M.Q.put M.H.id) r.J M.Q.K ∧
    (∀ x, M.D.valid (M.D.U.pair (M.suggest c x) x)) ∧
    ∀ {Z A} {y : V.obj → Point M.D.T.rat.H} {x : V.obj → Point G},
      Family V Z A → Sample M.D.T.m Z A y → Sample P₁ Z A x →
      Sample M.D.T.m Z A (fun t => M.repair c (y t) (x t))

theorem standard (L : Rational.Line V) (s : Assignment P P₁) (g : Abelian G) (l : Law P₁)
    (c : Section s) : StandardWords L s := by
  obtain ⟨M⟩ := words L s g l
  obtain ⟨r⟩ := Sparse.realize M.law
  exact ⟨M,c,r,r.abelian M.swap,M.suggested c,fun a b h => M.repair_plot c a b h⟩

theorem standard_words (F : Factorial V) (E : Resolution.Cover V) :
    ∃ (C : AdicForms.Source F) (S : AdicTor.Base F) (Y : Rational.Dual E.K S.H)
      (v : Spread.Reading S E Y), StandardWords E.L (projection C.L.Q) ∧
        StandardWords E.L (evaluation v) := by
  obtain ⟨C⟩ := AdicForms.source F
  obtain ⟨S⟩ := AdicTor.base F
  obtain ⟨Y⟩ := Rational.dual E.K S.swap
  obtain ⟨v⟩ := Spread.reading S E Y
  obtain ⟨c⟩ := identity C.L.Q
  exact ⟨C,S,Y,v,standard _ _ C.L.swap C.L.law c,standard _ _ S.L.swap S.L.law (sectionAt v)⟩

end AdicWord
end Interval
end IU1636.Relative
