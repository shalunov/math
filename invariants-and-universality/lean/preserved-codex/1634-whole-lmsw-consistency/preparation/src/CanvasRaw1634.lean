import NativeHeight1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

abbrev tile (V : ZFCModel.{0}) (s d a e : V.obj) := V.ordered (V.ordered s d) (V.ordered a e)
abbrev stages (V : ZFCModel.{0}) (p : V.obj) := π₀ V (π₀ V p)
abbrev vertices (V : ZFCModel.{0}) (p : V.obj) := π₁ V (π₀ V p)
abbrev ink (V : ZFCModel.{0}) (p : V.obj) := π₀ V (π₁ V p)
abbrev bits (V : ZFCModel.{0}) (p : V.obj) := π₁ V (π₁ V p)

theorem stDF (V : ZFCModel.{0}) : InternalFn V (stages V) :=
  fun i => fieldDF V false (fieldDF V false i)
theorem vtDF (V : ZFCModel.{0}) : InternalFn V (vertices V) :=
  fun i => fieldDF V true (fieldDF V false i)
theorem inkDF (V : ZFCModel.{0}) : InternalFn V (ink V) :=
  fun i => fieldDF V false (fieldDF V true i)
theorem bitsDF (V : ZFCModel.{0}) : InternalFn V (bits V) :=
  fun i => fieldDF V true (fieldDF V true i)

def Region (V : ZFCModel.{0}) (X Y : V.obj) :=
  V.sub X Y ∧ V.AtMost X V.omega

def Raw (V : ZFCModel.{0}) (T R p : V.obj) :=
  p = tile V (stages V p) (vertices V p) (ink V p) (bits V p) ∧
  Region V (stages V p) T ∧ Region V (vertices V p) V.omegaTwo ∧
  Edges V (stages V p) (vertices V p) (ink V p) ∧ V.sub (ink V p) R ∧
  Edges V (vertices V p) (vertices V p) (bits V p)

theorem rawDP (V : ZFCModel.{0}) (T R : V.obj) : Internal3 V (fun p _ _ => Raw V T R p) := by
  intro X C p a b v _ _
  have s := stDF V v
  have d := vtDF V v
  have r := inkDF V v
  have e := bitsDF V v
  refine (DP.eq v ((s.ordered d).ordered (r.ordered e))).both ?_
  refine ((DP.sub s (DF.const _ _)).both (DP.bound s (DF.const _ _))).both ?_
  refine ((DP.sub d (DF.const _ _)).both (DP.bound d (DF.const _ _))).both ?_
  have test {s d e : X → V.obj} (i : DF C s) (j : DF C d) (k : DF C e) :
      DP C (fun x => Edges V (s x) (d x) (e x)) := by
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) k.up)
    apply DP.some
    apply DP.some
    refine (DP.mem (DF.here _).up i.up.up.up).both ((DP.mem (DF.here _) j.up.up.up).both ?_)
    slots1634
  exact (test s d r).both ((DP.sub r (DF.const _ _)).both (test d d e))

theorem endpoints (e : Edges V X Y Z) (h : V.atPair Z x y) : V.mem x X ∧ V.mem y Y := by
  obtain ⟨_,_,a,b,w⟩ := e _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
  exact ⟨a,b⟩

theorem Raw.pt (a : Raw V T R p) (b : V.atPair (ink V p) i x) :
    V.mem i (stages V p) ∧ V.mem x (vertices V p) := endpoints a.2.2.2.1 b

theorem Raw.ed (a : Raw V T R p) (b : V.atPair (bits V p) x y) :
    V.mem x (vertices V p) ∧ V.mem y (vertices V p) := endpoints a.2.2.2.2.2 b

def Agree (V : ZFCModel.{0}) (s d a b : V.obj) :=
  ∀ x y, V.mem x s → V.mem y d → (V.atPair a x y ↔ V.atPair b x y)

def Strong (V : ZFCModel.{0}) (p q : V.obj) :=
  V.sub (stages V q) (stages V p) ∧ V.sub (vertices V q) (vertices V p) ∧
  Agree V (stages V q) (vertices V q) (ink V p) (ink V q) ∧
  Agree V (vertices V q) (vertices V q) (bits V p) (bits V q)

theorem strongDP (V : ZFCModel.{0}) : Internal2 V (Strong V) := by
  intro X C p q i j
  have test {s d a b : X → V.obj} (k : DF C s) (l : DF C d) (u : DF C a) (w : DF C b) :
      DP C (fun x => Agree V (s x) (d x) (a x) (b x)) := by
    apply DP.every
    apply DP.every
    apply DP.imp (DP.mem (DF.here _).up k.up.up)
    apply DP.imp (DP.mem (DF.here _) l.up.up)
    exact (DP.atPair u.up.up (DF.here _).up (DF.here _)).iff
      (DP.atPair w.up.up (DF.here _).up (DF.here _))
  have s := stDF V j
  have d := vtDF V j
  exact (DP.sub s (stDF V i)).both ((DP.sub d (vtDF V i)).both
    ((test s d (inkDF V i) (inkDF V j)).both (test d d (bitsDF V i) (bitsDF V j))))

theorem refl (V : ZFCModel.{0}) (p : V.obj) : Strong V p p :=
  ⟨fun _ h => h,fun _ h => h,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Strong.trans (a : Strong V p q) (b : Strong V q r) : Strong V p r :=
  ⟨fun _ h => a.1 _ (b.1 _ h),fun _ h => a.2.1 _ (b.2.1 _ h),
   fun _ _ i j => (a.2.2.1 _ _ (b.1 _ i) (b.2.1 _ j)).trans (b.2.2.1 _ _ i j),
   fun _ _ i j => (a.2.2.2 _ _ (b.2.1 _ i) (b.2.1 _ j)).trans (b.2.2.2 _ _ i j)⟩

theorem Strong.marked (a : Strong V p q) (b : Raw V T R q) (f : V.atPair (ink V q) i x) :
    V.atPair (ink V p) i x := (a.2.2.1 _ _ (b.pt f).1 (b.pt f).2).mpr f
end Canvas
end
end IU1634.Native
