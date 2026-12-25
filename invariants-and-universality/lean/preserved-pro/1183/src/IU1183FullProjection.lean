module
public import IU1183VerticalCriterion
public import IU1183ControlledScope
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

variable {Y : Type u} [MetricSpace Y]

theorem ordinary_low (E : Type v) [NormedAddCommGroup E] :
    LowControl (id : Y → Y) E := by
  intro R hR
  obtain ⟨a,D,ca,pa,la,dd,e⟩ := Collapse.source_control R hR
  refine ⟨Homeomorph.refl _,fun y => a y / 2,D,fun _ => rfl,ca.div_const _,
    fun y => half_pos (pa y),fun y => by linarith [la y],dd,fun x => ?_⟩
  obtain ⟨U,hu,b⟩ := e x
  exact ⟨U,hu,fun z w s hs t ht c d hz hw => b z w s hs t ht c d
    (hz.trans_lt (half_lt_self (pa _))) (hw.trans_lt (half_lt_self (pa _)))⟩

theorem ordinary_upper (h : ConeCollapse Y) :
    UpperControl (id : Y → Y) (BoundaryHilbert Y) := by
  intro D hD
  obtain ⟨g,F,r,_,hk,hf,_,cr,comp,ctrl,eq,_,inv,nh⟩ := h D hD
  refine ⟨F,range g,r,hf,⟨hk.1,cr,?_,?_⟩,comp,ctrl⟩
  · rintro ⟨y,q⟩ hq
    obtain ⟨w,hw⟩ := ceiling_rim q
    have e : F (g (y,w),q) = (y,q) := by
      rw [eq]
      exact Prod.ext rfl (hw.symm.trans (point_eq ⟨zero_le_one,le_rfl⟩ (Eq.symm hq)))
    exact ⟨(y,w),(comp (g (y,w),q)).symm.trans (congrArg r e)⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨upper Y _ p,rfl,fun V hV => ?_⟩
    obtain ⟨P,op,hp,sub⟩ := nh p V hV
    rw [inv] at sub
    exact ⟨P,op.mem_nhds hp,sub⟩
end Vertical

variable {Y : Type u} [TopologicalSpace Y]

/-- Bing's condition for the actual first projection, including
smallness on all inverse neighborhoods and both prescribed controls. -/
theorem ControlledCollapse.projection_shrinks (h : ControlledCollapse.{w} Y) :
    NearShrinks (Prod.fst : Y × MetricCone (BoundaryHilbert Y) → Y) ∧
    Shrinks (Prod.fst : Y × MetricCone (BoundaryHilbert Y) → Y) := by
  let : IsCompletelyMetrizableSpace Y := h.1.1.2.1
  let := upgradeIsCompletelyMetrizable Y
  have hs : NearShrinks (Prod.fst : Y × MetricCone (BoundaryHilbert Y) → Y) :=
    Vertical.criterion (Vertical.ordinary_low _) (Vertical.ordinary_upper h.2.2.2.2.2)
  exact ⟨hs,hs.shrinks continuous_fst⟩

theorem ControlledCollapse.projection (h : ControlledCollapse.{w} Y) :
    NearHomeo (Prod.fst : Y × MetricCone (BoundaryHilbert Y) → Y) := by
  let : IsCompletelyMetrizableSpace Y := h.1.1.2.1
  let E := BoundaryHilbert Y
  let : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
  exact ⟨continuous_fst,h.projection_shrinks.2.approx continuous_fst
    (fun y => ⟨(y,coneVertex E),rfl⟩)⟩

#print axioms Vertical.ordinary_low
#print axioms Vertical.ordinary_upper
#check ControlledCollapse.projection_shrinks
#print axioms ControlledCollapse.projection_shrinks
#print axioms ControlledCollapse.projection
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

