import WordFormsScalar1636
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

theorem fixed (l : Law P₁) (g : Abelian G) (c : Clear G) (v : BorelFunctions.Roots P₁)
    (h : ∀ x, φ.val x L.mark = x) (y : Point L.H) :
    Regular P₁ P₁ (fun x => φ.val x y) := by
  obtain ⟨n,p,i,j,k⟩ := L.spans y
  obtain ⟨f,_,m,u⟩ := v n p
  have e (x : Point G) : φ.val x y = f (delta x i j)⁻¹ := by
    apply Rational.cancel g c p
    rw [u]
    have b := congrArg (Residue.right φ x).val k
    have a : (Residue.right φ x).val L.mark = x := h x
    simp only [delta,Arrow.times,Arrow.pow,Arrow.inverse,a,Arrow.one] at b
    exact eq_inv_of_mul_eq_one_left b
  intro Z A x a b
  simp only [e,delta]
  exact m a (l.inv a (l.mul a (powers_measurable l a b i) (l.inv a (powers_measurable l a b j))))

theorem multiply (T : Lattice L P) (Q : Presentation V L.H.carrier) :
    ∃ φ : Bilinear T.rat.H L.H T.rat.H, φ.Borel T.m Q T.m ∧ ∀ x, φ.val x L.mark = x := by
  have c := Rational.clear_sum T.rat L.clear
  obtain ⟨w,e⟩ := scalar L T.rat.abelian c (Rational.div_sum T.rat L.div)
  have l := Palette.law L.count T.q
  have r := Character.roots (B':=T.rat) T.high L.swap l (BorelFunctions.countable L.count L.div T.q)
  refine ⟨w,?_,e⟩
  intro Z A x y a u v
  have t := Palette.switch (δ:=fun i z => (w.val (x z) (Point.read L.H i)).v)
    a L.count v (fun i j => (w.df (u.dg j) (DG.read i)).val)
    (fun _ _ => fixed (φ:=w) T.rationals T.rat.abelian c r e _ a u)
  simpa only [Sample,Point.read_v] using t

end WordForms
end Interval
end IU1636.Relative
