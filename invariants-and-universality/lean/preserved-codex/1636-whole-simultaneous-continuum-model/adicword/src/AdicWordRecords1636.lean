import AdicWordChoose1636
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

abbrev Index (G : GroupCode V) := cross V G.carrier (Tag V)
abbrev labels (Q : Presentation V G.carrier) := Charts.pair Q (Charts.tags V)

def projection (Q : Presentation V G.carrier) : Assignment (labels Q) Q where
  val i := Point.read G (π₀ V i)
  df t := (DG.read (G:=G) (fieldDF _ false t)).val
  regular a h := Law.read (Charts.fst _ _ a h)

theorem identity (Q : Presentation V G.carrier) :
    Nonempty (Section (projection Q)) := by
  have e : V.mem V.empty (V.power V.omega) :=
    (V.laws.power_spec _ _).mpr fun _ h => (V.laws.empty_spec _ h).elim
  have j := pair_mem e (pair_mem e e)
  exact ⟨⟨fun x => V.ordered x.v (V.ordered V.empty (V.ordered V.empty V.empty)),fun x => x.val.ordered (DF.const _ _),
    fun x => pair_mem x.mem j,fun a h => Charts.ordered _ _ a h ((Charts.tags V).const a j),
    fun x => by
      simp only [projection,π₀_pair,Point.read_v,mul_inv_cancel]
      exact ⟨1,zero_lt_one,unit _⟩⟩⟩

open AdicTor (Base)
open Resolution (Cover)
open Rational (Dual)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}
variable (v : Spread.Reading S E Y)

def evaluation : Assignment v.R S.L.Q where
  val i := v.value.val (Point.read Y.H i) (E.q.sectionAt E.L.mark)
  df h := (v.value.df (DG.read h) (DG.const _ _)).val
  regular a h := v.borel a (Law.read h) (v.Q.const a (Point.mem _))

def sectionAt : Section (evaluation v) where
  val x := (v.choose x).v
  df h := (v.df h).val
  mem x := Point.mem _
  regular a h := v.regular a h
  correct x := by
    simp only [evaluation,Point.read_v]
    exact v.repair x

theorem paired (C : AdicForms.Source F) :
    Nonempty (CompatibleWords E.L (projection C.L.Q)) ∧
      Nonempty (CompatibleWords E.L (evaluation v)) :=
  ⟨words _ _ C.L.swap C.L.law,words _ _ S.L.swap S.L.law⟩

end AdicWord
end Interval
end IU1636.Relative
