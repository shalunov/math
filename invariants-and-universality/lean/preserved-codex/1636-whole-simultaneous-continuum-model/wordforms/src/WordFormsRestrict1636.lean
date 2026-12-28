import WordFormsExtend1636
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
namespace WordForms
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
open AdicWord (Graph CompatibleWords Lattice Assignment Section projection)
variable {s : Assignment P P₁} {t : Assignment Q' P₂}
variable {L : Rational.Line V} {A₁ : Presentation V L.H.carrier} {φ : Bilinear G L.H G}

variable (U : CompatibleWords L s) (M : CompatibleWords L t)

theorem restrict {w : Bilinear G G H}
    {b : Bilinear U.D.T.rat.H U.D.T.rat.H M.D.T.rat.H}
    (f : Fits U M w b) (u : w.Borel P₁ P₁ P₂) (v : b.Borel U.D.T.m U.D.T.m M.D.T.m) :
    ∃ p : Bilinear U.H U.H M.H, p.Borel U.Q U.Q M.Q ∧
      (∀ x y, M.word.val (p.val x y) = b.val (U.word.val x) (U.word.val y)) ∧
      ∀ x y, M.record.val (p.val x y) = w.val (U.record.val x) (U.record.val y) := by
  let a := combine U M w b
  let t (x y) := Point.read M.H (a.val (U.r.val x) (U.r.val y)).v
  have e (x y) : M.r.val (t x y) = a.val (U.r.val x) (U.r.val y) :=
    M.r.back (compatible U M f x y)
  let p : Bilinear U.H U.H M.H := {
    val := t
    df := fun x y => DG.read (a.df (U.r.df x) (U.r.df y)).val
    left := by intro x y z;apply M.r.inj;rw [e,M.r.times,e,e,U.r.times,a.left]
    right := by intro x y z;apply M.r.inj;rw [e,M.r.times,e,e,U.r.times,a.right]
  }
  refine ⟨p,?_,?_,?_⟩
  · intro Z A x y h i j
    apply M.induced.mpr
    simp only [p,e]
    exact M.D.law.merge h (v h (U.word_plot h i) (U.word_plot h j))
      (u h (U.record_plot h i) (U.record_plot h j))
  · intro x y
    change (Heisenberg.row M.D.U).val (M.r.val (t x y)) = _
    rw [e]
    exact Heisenberg.row_eq _ _ _
  intro x y
  change (col M.D.U).val (M.r.val (t x y)) = _
  rw [e]
  exact Heisenberg.col_eq _ _ _

theorem separate (x y : Point M.H) (a : M.word.val x = M.word.val y)
    (b : M.record.val x = M.record.val y) : x = y :=
  M.r.inj (Heisenberg.projections M.D.U a b)

end WordForms
end Interval
end IU1636.Relative
