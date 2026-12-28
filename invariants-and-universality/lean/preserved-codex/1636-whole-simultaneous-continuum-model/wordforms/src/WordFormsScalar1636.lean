import AdicWordStandard1636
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

theorem scalar (L : Rational.Line V) (h : Abelian G) (c : Clear G) (v : Divisible G) :
    ∃ w : Bilinear G L.H G, ∀ x, w.val x L.mark = x := by
  obtain ⟨M,a⟩ := V.map_space L.H.carrier G.carrier
  obtain ⟨_,d⟩ := V.defineRel G.carrier M
    (fun x f => TorsionPairs.Linear L.H G f ∧ Residue.read G f L.mark = Point.read G x)
    ((TorsionPairs.linD _ _ (DF.here _)).both
      (IU16410.DP.eqG (Residue.readD (DF.here _) (DG.const _ _)) (DG.read DF.here1)))
  obtain ⟨f,m,e⟩ := select d (fun x _ => by
    obtain ⟨p,b⟩ := Spread.exists_scale L h v (Point.read G x)
    obtain ⟨l,r,s,w⟩ := TorsionPairs.encode p
    exact ⟨l,(a _).mpr r,s,(w _).trans b⟩)
  have u (x : Point G) : TorsionPairs.Linear L.H G (V.ev f x.v) ∧
      Residue.read G (V.ev f x.v) L.mark = x := by
    rw [ev_map m x.mem]
    simpa only [Point.read_v] using e _ x.mem
  let p (x : Point G) : Arrow L.H G :=
    ⟨Residue.read G (V.ev f x.v),fun y => Residue.readD (DF.const _ _) y,(u _).1⟩
  refine ⟨⟨fun x => (p x).val,fun x y => Residue.readD ((DF.const _ _).ev x.val) y,
    ?_,fun _ => Arrow.times _⟩,fun x => (u x).2⟩
  intro x y z
  let q : Arrow L.H G := ⟨fun t => (p x).val t * (p y).val t,
    fun t => ((p x).df t).mul ((p y).df t),by
      intro a b
      rw [Arrow.times,Arrow.times,mul_assoc,←mul_assoc ((p x).val b),
        h ((p x).val b),mul_assoc,←mul_assoc]⟩
  exact Spread.unique_scale L h c (p (x*y)) q ((u _).2.trans
    (congrArg₂ (· * ·) (u x).2.symm (u y).2.symm)) z

end WordForms
end Interval
end IU1636.Relative
