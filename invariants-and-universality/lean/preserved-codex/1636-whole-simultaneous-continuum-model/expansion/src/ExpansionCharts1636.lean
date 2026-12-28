import ExpansionLabels1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

def Chart (V : Sets.{0}) (L X G : V.obj) :=
  ∃ Z Y, V.Product X X Z ∧ V.Product L Z Y ∧ V.Map G Y X

def run (V : Sets.{0}) (G l x y : V.obj) :=
  V.app G (V.ordered l (V.ordered x y))

def act (V : ZFCModel.{0}) (G l x y : V.obj) :=
  V.ev G (V.ordered l (V.ordered x y))

theorem actDF (V : ZFCModel.{0}) (G : V.obj) : Equations.Ternary V (act V G) := by
  intro _ _ _ _ _ a b c
  exact (DF.const _ G).ev (a.ordered (b.ordered c))

structure DisplaysOps (V : ZFCModel.{0}) (L X G : V.obj)
    (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  chart : Chart V.toSets L X G
  atSlot : ∀ ⦃l x y⦄, V.mem l L → V.mem x X → V.mem y X → run V.toSets G l x y = μ l x y

theorem chart_map : Chart V.toSets L X H ↔ V.Map H (cross V L (sq V X)) X := by
  refine ⟨?_,fun h => ⟨_,_,cross_spec V _ _,cross_spec V _ _,h⟩⟩
  rintro ⟨Z,Y,z,y,h⟩
  obtain rfl : Z = sq V X := V.laws.ext _ _ fun t => (z t).trans (cross_spec V _ _ t).symm
  obtain rfl : Y = cross V L (sq V X) := V.laws.ext _ _ fun t => (y t).trans (cross_spec V _ _ t).symm
  exact h

theorem displays (h : Chart V.toSets L X H) : DisplaysOps V L X H (act V H) :=
  ⟨h,fun _ _ _ a b c => (ev_map (chart_map.mp h) (pair_mem a (pair_mem b c))).symm⟩

theorem DisplaysOps.closed (h : DisplaysOps V L X H μ) : Equations.Closed V L X μ := by
  intro l hl x y a b
  rw [←h.atSlot hl a b]
  exact ((chart_map.mp h.chart).2 _ (pair_mem hl (pair_mem a b))).1

theorem make_chart (d : Equations.Ternary V μ) (c : Equations.Closed V L X μ) :
    ∃ H, DisplaysOps V L X H μ := by
  obtain ⟨H,h,r⟩ := V.func (cross V L (sq V X)) X
    (fun t => μ (π₀ V t) (arg V t) (res V t))
    (d (fieldDF V false (DF.input V)) (argDF V (DF.input V)) (resDF V (DF.input V)))
    (fun _ p => c _ (first p) (first (second p)) (second (second p)))
  refine ⟨H,chart_map.mpr h,?_⟩
  intro l x y a b g
  have t := pair_mem a (pair_mem b g)
  rw [run,←ev_map h t,r _ t,arg,res,π₀_pair,π₁_pair,π₀_pair,π₁_pair]

end Expansion
end Interval
end IU1636.Relative
