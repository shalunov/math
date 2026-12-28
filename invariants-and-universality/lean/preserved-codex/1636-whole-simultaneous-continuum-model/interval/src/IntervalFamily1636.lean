import IntervalPowers1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

/-- All choices in a small family share a single internal tuple numbering. -/
theorem image_family {φ : V.obj → V.obj} (d : InternalFn V φ) (U : V.obj) :
    ∃ S, (∀ t, V.mem t S ↔ ∃ i, V.mem i U ∧ φ i = t) ∧ V.AtMost S U := by
  obtain ⟨B,h⟩ := IU16410.Construct.replace (A:=U) (fun i t => φ i = t)
    (DP.eq (d DF.here1) (DF.here _)) (fun _ _ => ⟨_,rfl,fun _ e => e.symm⟩)
  exact image_sub d U B fun i hi => (h _).mpr ⟨i,hi,rfl⟩

theorem common_space {φ : V.obj → V.obj} (d : InternalFn V φ)
    (u : V.AtMost U V.omegaTwo) (w : ∀ h, V.mem h U → V.AtMost (φ h) V.omegaTwo) :
    ∃ X, V.AtMost X V.omegaTwo ∧ ∀ h, V.mem h U → V.sub (φ h) X := by
  obtain ⟨S,s,v⟩ := image_family d U
  refine ⟨V.sUnion S,count_union_bound (inf_two V) (IU16410.ZFCModel.trans v u) ?_,?_⟩
  · intro Y a
    obtain ⟨i,m,rfl⟩ := (s _).mp a
    exact w _ m
  exact fun h m x hx => (V.laws.union_spec _ _).mpr ⟨_,(s _).mpr ⟨_,m,rfl⟩,hx⟩

def cross (V : ZFCModel.{0}) (X Y : V.obj) :=
  collect V fun z => ∃ x y, V.mem x X ∧ V.mem y Y ∧ z = V.ordered x y

theorem cross_spec (V : ZFCModel.{0}) (X Y : V.obj) : V.Product X Y (cross V X Y) :=
  collect_iff (V.cartesian X Y)

theorem crossBin (V : ZFCModel.{0}) : Binary V (cross V) := by
  intro _ _ f g a b
  exact collect_df (fun z t => ∃ x y, V.mem x (f z) ∧ V.mem y (g z) ∧ t = V.ordered x y)
    (DP.some (DP.some ((DP.mem DF.here1 a.up.up.up).both ((DP.mem (DF.here _) b.up.up.up).both
      (DP.eq DF.here2 (DF.here1.ordered (DF.here _))))))) (fun _ => V.cartesian _ _)

theorem pair_mem (h : V.mem x X) (s : V.mem y Y) : V.mem (V.ordered x y) (cross V X Y) :=
  pair_of (cross_spec V _ _) h s

theorem cross_low (a : V.AtMost X V.omegaTwo) (b : V.AtMost Y V.omegaTwo) :
    V.AtMost (cross V X Y) V.omegaTwo := product_low (cross_spec V _ _) (inf_two V) a b

def quad (V : ZFCModel.{0}) (S : V.obj → V.obj → V.obj → V.obj → Prop) :=
  ∀ {X : Type} {C : V.Ctx X} {a b c d}, DF C a → DF C b → DF C c → DF C d →
    DP C (fun z => S (a z) (b z) (c z) (d z))

structure TestsAt (V : ZFCModel.{0}) where
  tuples : V.obj → V.obj
  zero : V.obj → V.obj → V.obj → Prop
  one : V.obj → V.obj → V.obj → Prop
  test : V.obj → V.obj → V.obj → V.obj → Prop
  dom : InternalFn V tuples
  d0 : Internal3 V zero
  d1 : Internal3 V one
  d2 : quad V test

end Interval
end IU1636.Relative
