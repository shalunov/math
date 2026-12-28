import IntervalBound1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

abbrev obj (V : ZFCModel.{0}) (H : V.obj) := π₀ V H
abbrev mul (V : ZFCModel.{0}) (H x y : V.obj) := V.ev (π₁ V H) (V.ordered x y)
def Assoc (V : ZFCModel.{0}) (X : V.obj) (μ : V.obj → V.obj → V.obj) :=
  ∀ ⦃x y z⦄, V.mem x X → V.mem y X → V.mem z X → μ (μ x y) z = μ x (μ y z)
def Zero (V : ZFCModel.{0}) (X : V.obj) (μ : V.obj → V.obj → V.obj) (o : V.obj) :=
  V.mem o X ∧ ∀ x, V.mem x X → μ o x = o ∧ μ x o = o

def Semi (V : ZFCModel.{0}) (H : V.obj) :=
  (∃ x, V.mem x (obj V H)) ∧
  V.Map (π₁ V H) (cross V (obj V H) (obj V H)) (obj V H) ∧ Assoc V (obj V H) (mul V H)

theorem mulDF (V : ZFCModel.{0}) (H : V.obj) : Binary V (mul V H) := by
  intro _ _ _ _ a b
  exact (DF.const _ _).ev (a.ordered b)

theorem Semi.closed (v : Semi V H) : OnSet V (obj V H) (mul V H) :=
  fun _ _ a b => ev_mem v.2.1 (pair_mem a b)

structure Embeds (V : ZFCModel.{0}) (X : V.obj) (μ : V.obj → V.obj → V.obj) (H f : V.obj) : Prop where
  map : V.Map f X (obj V H)
  inj : V.InjOn f X
  hom : ∀ ⦃x y⦄, V.mem x X → V.mem y X → V.ev f (μ x y) = mul V H (V.ev f x) (V.ev f y)

abbrev packet (V : ZFCModel.{0}) (p z r w b u v t : V.obj) :=
  V.ordered (datum V p z r w) (datum V b u v t)

abbrev sq (V : ZFCModel.{0}) (X : V.obj) := cross V X X
abbrev four (V : ZFCModel.{0}) (X : V.obj) := sq V (sq V X)
abbrev eight (V : ZFCModel.{0}) (X : V.obj) := sq V (four V X)

theorem packet_mem {v : V.obj}
    (p' : V.mem p X) (z' : V.mem z X) (r' : V.mem r X) (w' : V.mem w X)
    (b' : V.mem b X) (u' : V.mem u X) (v' : V.mem v X) (t' : V.mem t X) :
    V.mem (packet V p z r w b u v t) (eight V X) :=
  pair_mem (pair_mem (pair_mem p' z') (pair_mem r' w')) (pair_mem (pair_mem b' u') (pair_mem v' t'))

theorem eight_low (h : V.AtMost X V.omegaTwo) : V.AtMost (eight V X) V.omegaTwo :=
  let a := cross_low h h
  let b := cross_low a a
  cross_low b b

theorem first (h : V.mem x (cross V A B)) : V.mem (π₀ V x) A := by
  obtain ⟨_,_,u,_,rfl⟩ := (cross_spec V A B _).mp h
  rwa [π₀_pair]

theorem second (h : V.mem x (cross V A B)) : V.mem (π₁ V x) B := by
  obtain ⟨_,_,_,u,rfl⟩ := (cross_spec V A B _).mp h
  rwa [π₁_pair]

theorem sqDF (V : ZFCModel.{0}) : InternalFn V (sq V) := by
  intro _ _ _ d
  exact crossBin V d d

end Multiplication
end Interval
end IU1636.Relative
