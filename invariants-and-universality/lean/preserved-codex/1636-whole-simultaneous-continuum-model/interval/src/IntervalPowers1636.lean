import IntervalVectors1636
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

open IU16410.Construct (image image_iff small_closure)
abbrev Binary (V : ZFCModel.{0}) := IU16410.Construct.Bin V

def powerOp (V : ZFCModel.{0}) (I : V.obj) (μ : V.obj → V.obj → V.obj) (x y : V.obj) :=
  vec V I (fun t => μ (V.ev x t) (V.ev y t))

variable {μ ν : V.obj → V.obj → V.obj}

theorem opFn (h : Binary V μ) (x y : V.obj) :
    InternalFn V (fun t => μ (V.ev x t) (V.ev y t)) := by
  intro _ _ _ d
  exact h ((DF.const _ _).ev d) ((DF.const _ _).ev d)

theorem powerBin (h : Binary V μ) (I : V.obj) : Binary V (powerOp V I μ) := by
  intro _ _ u v a b
  exact vectorsDF (φ:=fun z t => μ (V.ev (u z) t) (V.ev (v z) t))
    (fun _ => opFn h _ _) (h (a.up.up.ev (DF.here _)) (b.up.up.ev (DF.here _)))

def OnSet (V : ZFCModel.{0}) (X : V.obj) (μ : V.obj → V.obj → V.obj) :=
  ∀ ⦃x y⦄, V.mem x X → V.mem y X → V.mem (μ x y) X

theorem powerClosed (h : Binary V μ) (b : OnSet V X μ)
    (s : ∀ x, V.mem x S ↔ V.Map x I X) : OnSet V S (powerOp V I μ) := by
  intro x y u v
  exact (s _).mpr (vector (opFn h x y) fun _ a =>
    b (ev_mem ((s _).mp u) a) (ev_mem ((s _).mp v) a))

theorem powerVal (h : Binary V μ) (b : OnSet V X μ)
    (u : V.Map x I X) (v : V.Map y I X) (a : V.mem t I) :
    V.ev (powerOp V I μ x y) t = μ (V.ev x t) (V.ev y t) :=
  read (opFn h x y) (fun _ e => b (ev_mem u e) (ev_mem v e)) a

theorem small_subpower (h : Binary V μ) (b : OnSet V X μ)
    (g : Binary V ν) (c : OnSet V X ν)
    (u : ∀ x, V.mem x A → V.Map x I X) (v : V.AtMost A V.omegaTwo) :
    ∃ Y, V.sub A Y ∧ V.AtMost Y V.omegaTwo ∧ (∀ x, V.mem x Y → V.Map x I X) ∧
      OnSet V Y (powerOp V I μ) ∧ OnSet V Y (powerOp V I ν) := by
  obtain ⟨S,s⟩ := V.map_space I X
  have a : V.sub A S := fun _ t => (s _).mpr (u _ t)
  have f : Binary V (powerOp V I μ) := powerBin h I
  have p : Binary V (powerOp V I ν) := powerBin g I
  obtain ⟨Y,y,r,d,m⟩ := small_closure f p a (inf_two V) v
  refine ⟨Y,r,m,fun _ z => (s _).mp (y _ z),?_,?_⟩
  · intro x z j k
    apply d
    rw [IU16410.Construct.step,join_iff,join_iff]
    exact .inr (.inl ((image_iff f _).mpr ⟨powerClosed h b s (y _ j) (y _ k),x,z,j,k,rfl⟩))
  intro x z j k
  apply d
  rw [IU16410.Construct.step,join_iff,join_iff]
  exact .inr (.inr ((image_iff p _).mpr ⟨powerClosed g c s (y _ j) (y _ k),x,z,j,k,rfl⟩))

theorem ev_ext (a : V.Map x I X) (b : V.Map y I X)
    (u : ∀ t, V.mem t I → V.ev x t = V.ev y t) : x = y := by
  apply V.map_ext a b
  intro t h
  rw [←ev_map a h,←ev_map b h,u _ h]

end Interval
end IU1636.Relative
