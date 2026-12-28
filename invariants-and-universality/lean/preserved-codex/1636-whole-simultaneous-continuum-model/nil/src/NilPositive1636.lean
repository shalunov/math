import NilEmbedding1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

def Single (V : Sets.{0}) (E : V.obj) :=
  ∃ Y N d, Model V E Y N d ∧ V.AtMost Y V.omegaTwo ∧
    ∀ X M o, Model V E X M o → V.AtMost X V.omegaTwo → Includes V X M o Y N d

def Positive (V : Sets.{0}) := ∀ E, ¬Fails V E → Single V E

theorem one (s : Trivial V E) : Single V.toSets E := by
  let Y := V.singleton V.empty
  have e : V.mem V.empty Y := (V.singleton_iff_mem _ _).mpr rfl
  let g : V.obj → V.obj → V.obj := fun _ _ => V.empty
  have b : Binary V g := by intro _ _ _ _ _ _;exact DF.const _ _
  obtain ⟨N,h⟩ := tabulate b (X:=Y) (fun _ _ _ _ => e)
  have same (i) (t : V.mem i Y) : i = V.empty := (V.singleton_iff_mem _ _).mp t
  refine ⟨Y,N,V.empty,h.model.mpr ⟨?_,⟨e,?_⟩,?_⟩,finite_low (V.finite_single _) (inf_two V),?_⟩
  · intro _ _ _ _ _ _
    rfl
  · intro _ _
    exact ⟨rfl,rfl⟩
  · intro _ _ _ _ _ _ a c _ _ _ r
    exact (same _ (ev_mem r.1 a)).trans (same _ (ev_mem r.1 c)).symm
  intro X M o m _
  obtain ⟨f,q,_⟩ := V.func X Y (fun _ => V.empty) (DF.const _ _) (fun _ _ => e)
  have k (x) (a : V.mem x X) := same _ (q.2 x a).1
  have t := s _ _ _ (object.mpr m)
  refine ⟨f,q,fun _ _ a c _ => (t _ a).trans (t _ c).symm,k _ m.2.1,?_⟩
  intro x y a c
  rw [h.same (q.2 _ a).1 (q.2 _ c).1]
  exact k _ (((table_map.mp m.1.1).2 _ (pair_mem a c)).1)

theorem law (h : ¬ Fails V.toSets E) : Law V E := by
  intro X o M a x y z p q r
  by_contra e
  have w := represents a.table
  apply h
  refine ⟨X,M,o,object.mp a,x,y,z,p,q,r,?_⟩
  rw [w.same p q,w.same (w.closed p q) r]
  exact e

theorem positive (d : Adec V) : Positive V.toSets := by
  intro E e
  by_cases t : Trivial V E
  · exact one t
  obtain ⟨_,B,F,b,f⟩ := d
  have l := law e
  obtain ⟨N,h,m⟩ := build l t b f
  exact ⟨_,N,_,object.mp h,small V,fun _ _ _ a u => embedding l b f h m (object.mpr a) u⟩

end Nil
end Interval
end IU1636.Relative
