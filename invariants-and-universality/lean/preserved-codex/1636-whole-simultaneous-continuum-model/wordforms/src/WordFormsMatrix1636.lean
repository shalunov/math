import WordFormsPlot1636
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

theorem matrix (T : Lattice L P) (U : Lattice L Q')
    (f : V.obj → V.obj → Point U.rat.H) (d : Binary V (fun i j => (f i j).v))
    (h : ∀ {Z A} {α β : V.obj → V.obj}, Family V Z A → P.Plot Z A α → P.Plot Z A β →
      Sample U.m Z A (fun t => f (α t) (β t))) :
    ∃ w : Bilinear T.rat.H T.rat.H U.rat.H, w.Borel T.m T.m U.m ∧
      ∀ i, V.mem i I → ∀ j, V.mem j I →
        w.val (T.rat.atom i L.mark) (T.rat.atom j L.mark) = f i j := by
  obtain ⟨m,b,e⟩ := multiply U T.q
  let r : Matrix I I L.H L.H U.rat.H := {
    val := fun i j x y => m.val (m.val (f i j) x) y
    df := fun i j x y => m.df (m.df (show DG _ _ from d i j) x) y
    left := by intro i _ j _ x y z;rw [m.right,m.left]
    right := fun _ _ _ _ _ => m.right _
  }
  have k : r.Borel P P T.q T.q U.m :=
    fun a i j x y => b a (b a (h a i j) x) y
  obtain ⟨w,q,l⟩ := r.interpolate T.rat T.rat T.high T.high U.rat.abelian U.rationals k
  exact ⟨w,q,fun i a j c => (l i a j c _ _).trans (by simp only [r,e])⟩

variable {U : CompatibleWords L s} {M : CompatibleWords L t}

def Fits (U : CompatibleWords L s) (M : CompatibleWords L t)
    (w : Bilinear G G H)
    (b : Bilinear U.D.T.rat.H U.D.T.rat.H M.D.T.rat.H) :=
  ∀ i, V.mem i I → ∀ j, V.mem j I →
    M.D.valid (M.D.U.pair (b.val (U.D.T.rat.atom i L.mark) (U.D.T.rat.atom j L.mark))
      (w.val (s.val i) (s.val j)))

end WordForms
end Interval
end IU1636.Relative
