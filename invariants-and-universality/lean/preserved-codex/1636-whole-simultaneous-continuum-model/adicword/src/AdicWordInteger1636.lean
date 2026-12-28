import SpreadRight1636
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

structure Inclusion (Z : Integers V) (L : Rational.Line V) where
  r : Arrow Z.G L.H
  mark : r.val Z.gen = L.mark
  cut : Point L.H → Point Z.G
  df : Internal cut
  inverse : ∀ x, cut (r.val x) = x
  one : cut 1 = 1

theorem inclusion (Z : Integers V) (L : Rational.Line V) : Nonempty (Inclusion Z L) := by
  obtain ⟨r,a⟩ := Z.choose L.swap L.mark
  have s : Compatible L.mark Z.gen := by
    intro n e
    have l : n=0 := Classical.byContradiction fun i => L.ne (L.clear _ ⟨n,N.pos i,e⟩)
    rw [l,start]
  have ker (y) (h : r.val y = 1) : y = 1 := by
    obtain ⟨i,j,k⟩ := Z.spans y
    have m := congrArg r.val k
    simp only [delta,r.times,r.pow,r.inverse,a,h,one_mul,r.one] at m
    rw [delta,mul_inv_eq_one.mpr (Summands.coincide s (mul_inv_eq_one.mp m)),mul_one] at k
    exact k
  have inj : Function.Injective r.val := by
    intro x y h
    exact mul_inv_eq_one.mp (ker _ (by rw [r.times,r.inverse,h,mul_inv_cancel]))
  obtain ⟨_,d⟩ := V.defineRel L.H.carrier Z.G.carrier
    (fun y z => ∀ x : Point Z.G, r.val x = Point.read L.H y → Point.read Z.G z = x)
    (IU16410.DP.allG ((IU16410.DP.eqG (r.df (DG.read (DF.here _))) (DG.read DF.here1.up)).imp
      (IU16410.DP.eqG (DG.read DF.here1) (DG.read (DF.here _)))))
  obtain ⟨f,m,k⟩ := select d (fun y _ => by
    by_cases h : ∃ x, r.val x = Point.read L.H y
    · obtain ⟨x,t⟩ := h
      exact ⟨x.v,x.mem,fun z e => (Point.read_v x).trans (inj (t.trans e.symm))⟩
    exact ⟨_,Z.G.unit_mem,fun z e => (h ⟨z,e⟩).elim⟩)
  let c (y : Point L.H) := Point.read Z.G (V.ev f y.v)
  have b (x) : c (r.val x) = x := by
    unfold c
    rw [ev_map m (r.val x).mem]
    exact k _ (r.val x).mem x (Point.read_v _).symm
  exact ⟨⟨r,a,c,fun x => DG.read ((DF.const _ _).ev x.val),b,by simpa only [r.one] using b 1⟩⟩

end AdicWord
end Interval
end IU1636.Relative
