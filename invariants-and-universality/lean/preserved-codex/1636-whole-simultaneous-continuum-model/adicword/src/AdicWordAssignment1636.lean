import AdicWordInteger1636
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

structure Assignment (P : Presentation V I) (R : Presentation V G.carrier) where
  val : V.obj → Point G
  df : InternalFn V (fun i => (val i).v)
  regular : ∀ {Z A} {α : V.obj → V.obj}, Family V Z A → P.Plot Z A α →
    Sample R Z A (fun t => val (α t))

theorem coefficient (U : Integers V) (Q : Presentation V U.G.carrier)
    (s : Assignment P P₁) (g : Abelian G) (l : Law P₁) :
    ∃ φ : V.obj → Point U.G → Point G, Coefficients φ ∧ Preserves I φ ∧
      (∀ i, φ i U.gen = s.val i) ∧
      ∀ {Z A} {β : V.obj → V.obj} {x : V.obj → Point U.G},
        Family V Z A → P.Plot Z A β → Sample Q Z A x →
        Sample P₁ Z A (fun t => φ (β t) (x t)) := by
  obtain ⟨f,j⟩ := Resolution.scale U g
  let p (i : V.obj) : Arrow U.G G :=
    ⟨Residue.read G (V.ev f (s.val i).v),fun x => Residue.readD (DF.const _ _) x,(j _).1⟩
  have b (i) : (p i).val U.gen = s.val i := (j _).2
  have d : Coefficients (fun i => (p i).val) :=
    fun i x => Residue.readD ((DF.const _ _).ev (s.df i)) x
  refine ⟨fun i => (p i).val,fun i x => d i x,fun _ _ => Arrow.times _,b,?_⟩
  intro Z A β x a h k
  have u := s.regular a h
  have r (y : Point U.G) : Sample P₁ Z A (fun t => (p (β t)).val y) := by
    obtain ⟨i,j,e⟩ := U.spans y
    have v (l) : (p l).val y = (delta (s.val l) i j)⁻¹ := by
      have w := congrArg (p l).val e
      simp only [delta,(p l).times,(p l).pow,(p l).inverse,(p l).one,b] at w
      exact eq_inv_of_mul_eq_one_left w
    simp only [v,delta]
    exact l.inv a (l.mul a (powers_measurable l a u _) (l.inv a (powers_measurable l a u _)))
  have q := Palette.switch (δ:=fun y t => ((p (β t)).val (Point.read U.G y)).v)
    a U.count k (fun i t => (d (h.1 t) (DG.read i)).val) (fun _ _ => r _)
  simpa only [Sample,Point.read_v] using q

end AdicWord
end Interval
end IU1636.Relative
