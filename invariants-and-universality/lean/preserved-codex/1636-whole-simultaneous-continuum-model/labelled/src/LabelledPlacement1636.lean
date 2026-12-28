import LabelledDecoder1636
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
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

def position (D' : Layout Q (Tags V) V.omegaTwo) (l k i : V.obj) :=
  if V.mem i V.omegaTwo then D'.idx.out (V.ev k i) else D'.idx.lin (V.ev l i)

theorem place (D' : Layout Q (Tags V) V.omegaTwo) (u : V.Map l J (Tags V)) (v : V.InjOn l J)
    (h : V.Map k J V.omegaTwo) (g : V.InjOn k J) :
    ∃ m, V.Map m J D'.idx.I ∧ V.InjOn m J ∧ ∀ i, V.mem i J → V.ev m i = position D' l k i := by
  have d : InternalFn V (position D' l k) := fun a =>
    branch (DP.mem a.up (DF.const _ _)) (D'.idx.outDF ((DF.const _ _).ev a))
      (D'.idx.linDF ((DF.const _ _).ev a))
  obtain ⟨m,a,c⟩ := V.func J D'.idx.I _ (d (DF.input V)) (by
    intro i y
    unfold position
    split
    · exact D'.idx.last (ev_mem h y)
    exact D'.idx.first (ev_mem u y))
  refine ⟨_,a,?_,c⟩
  intro i j x y e
  rw [←ev_map a x,←ev_map a y,c _ x,c _ y,position,position] at e
  split at e <;> split at e
  · exact ev_inj h g x y (D'.idx.out_inj (ev_mem h x) (ev_mem h y) e)
  · exact (D'.idx.diff (ev_mem u y) (ev_mem h x) e.symm).elim
  · exact (D'.idx.diff (ev_mem u x) (ev_mem h y) e).elim
  exact ev_inj u v x y (D'.idx.lin_inj (ev_mem u x) (ev_mem u y) e)

theorem Aligned.agree (a : Aligned G' T J f C) (h : V.Next V.omegaTwo T)
    (u : Linear G' Q α) (v : Linear G' Q β)
    (k : ∀ i, V.mem i J → V.mem i V.omegaTwo → α (V.ev f i) = β (V.ev f i)) :
    ∀ ⦃x⦄, V.mem x G'.X → V.mem x C → α x = β x := by
  intro x m n
  apply (diff_zero Q (u.into m) (v.into m)).mp
  apply a.initial h (u.sum (v.scale (minus_mem s))) _ n
  intro i b c
  exact (diff_zero Q (u.into (a.mem b)) (v.into (a.mem b))).mpr (k _ b c)

structure Matched (D' : Layout Q (Tags V) V.omegaTwo) (G' : Space s)
    (J f l k r t : V.obj) : Prop extends Frame G' Q r t where
  marks : V.Map k J V.omegaTwo
  labels : V.Map l J (Tags V)
  inj : V.InjOn l J
  early : ∀ ⦃i⦄, V.mem i J → V.mem i V.omegaTwo →
    V.ev r (V.ev f i) = D'.val (V.ev k i)
  late : ∀ ⦃i⦄, V.mem i J → ¬V.mem i V.omegaTwo →
    V.ev r (V.ev f i) = D'.gen (V.ev l i)

theorem matched (D' : Layout Q (Tags V) V.omegaTwo) (a : Basis G' T J f)
    (u : V.Map l J (Tags V)) (v : V.InjOn l J) (h : V.Map k J V.omegaTwo) (g : V.InjOn k J) :
    ∃ r t, Matched D' G' J f l k r t := by
  obtain ⟨m,w,i,c⟩ := place D' u v h g
  obtain ⟨r,t,q,e⟩ := a.relabel D'.basis.toBasis w i
  refine ⟨r,t,q,h,u,v,?_,?_⟩
  · intro j m n
    rw [e _ m,c _ m,position,ite_eq_left n]
    rfl
  intro j m n
  rw [e _ m,c _ m,position,ite_eq_right n]
  rfl

end Labelled
end Interval
end IU1636.Relative
