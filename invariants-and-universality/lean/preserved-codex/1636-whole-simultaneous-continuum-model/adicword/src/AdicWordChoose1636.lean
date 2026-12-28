import AdicWordSubgroup1636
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

variable {s : Assignment P P₁}
structure Section (s : Assignment P P₁) where
  val : Point G → V.obj
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DF 𝒞 (fun t => val (x t))
  mem : ∀ x, V.mem (val x) I
  regular : ∀ {Z A} {x : V.obj → Point G}, Family V Z A → Sample P₁ Z A x →
    P.Plot Z A (fun t => val (x t))
  correct : ∀ x, Tor (x * (s.val (val x))⁻¹)

namespace CompatibleWords
variable (M : CompatibleWords L' s) (c : Section s)

def suggest (x : Point G) := M.D.T.rat.atom (c.val x) L'.mark

theorem suggestD : Internal (M.suggest c) :=
  fun x => M.D.T.rat.atomD (c.df x) (DG.const _ _)

theorem suggested (x : Point G) : M.D.valid (M.D.U.pair (M.suggest c x) x) :=
  (M.D.difference _ _ _ (M.D.letter _ (c.mem x))).mpr (c.correct x)

theorem suggest_plot : Regular P₁ M.D.T.m (M.suggest c) :=
  fun a h => M.D.T.atom a (c.regular a h) (M.D.T.q.const a L'.mark.mem)

def repair (y : Point M.D.T.rat.H) (x : Point G) :=
  if M.D.valid (M.D.U.pair y x) then y else M.suggest c x

theorem repairD {y : 𝒳 → Point M.D.T.rat.H} {x : 𝒳 → Point G} (u : DG 𝒞 y) (v : DG 𝒞 x) :
    DG 𝒞 (fun t => M.repair c (y t) (x t)) := by
  unfold repair
  unfold DG
  simp only [apply_ite Point.v]
  exact branch (P:=fun t => M.D.valid (M.D.U.pair (y t) (x t))) (M.D.subgroup.1 (M.D.U.pairD u.up v.up)) u.val (M.suggestD c v).val

theorem repaired (y : Point M.D.T.rat.H) (x : Point G) :
    M.D.valid (M.D.U.pair (M.repair c y x) x) := by
  unfold repair
  split
  · assumption
  exact M.suggested c x

theorem repair_plot {y : V.obj → Point M.D.T.rat.H} {x : V.obj → Point G}
    (a : Family V Z A) (b : Sample M.D.T.m Z A y) (h : Sample P₁ Z A x) :
    Sample M.D.T.m Z A (fun t => M.repair c (y t) (x t)) := by
  have u := M.D.borel a (M.D.law.merge a b h)
  have f : InternalFn V (fun t => (M.repair c (y t) (x t)).v) :=
    fun t => (M.repairD c (b.dg t) (h.dg t)).val
  simp only [Sample,repair,apply_ite Point.v] at f ⊢
  exact choose_plot _ a u f b (M.suggest_plot c a h)
end CompatibleWords

end AdicWord
end Interval
end IU1636.Relative
