module
public import WeightedMaskedAreaLower16
public import ECCountPriorDiscFrontier16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open BoundaryNet
def depthRegion (U:Set Plane)(G:Plane→ℂ)(h:ℝ):Set Plane:={q|q∈U∧‖G q‖≤h}
theorem depthRegion_meas {U:Set Plane}{G:Plane→ℂ}(op:IsOpen U)(ag:ContinuousOn G U)(h:ℝ):MeasurableSet (depthRegion U G h):=by
  have m:Measurable (U.indicator G):=ag.measurable_piecewise continuousOn_const op.measurableSet
  have eq:depthRegion U G h=U∩{q|‖U.indicator G q‖≤h}:=by ext q;by_cases u:q∈U <;>simp [depthRegion,u]
  rw [eq];exact op.measurableSet.inter (measurableSet_le m.norm measurable_const)
theorem no_front_color {F G:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(ag:AnalyticOnNhd ℂ G U)
    {h:ℝ}{p:Plane}{r:ℝ}(ins:closedBall p r⊆U)(none:Disjoint (closedBall p r) (depthBoundary F G h)):
    ∀q∈closedBall p r,F q=0→∀ᶠz in 𝓝 q,z∈closedBall p r→F z=0→(z∈depthRegion U G h↔q∈depthRegion U G h):=by
  intro q qm fq;have u:=ins qm;have near:=op.mem_nhds u
  rcases lt_trichotomy ‖G q‖ h with low|edge|above
  · filter_upwards [near,(ag q u).continuousAt.norm.eventually_lt_const low] with z zu lz
    exact fun _ _=>iff_of_true ⟨zu,lz.le⟩ ⟨u,low.le⟩
  · have no:¬∃ᶠz in 𝓝 q,F z=0 ∧h<‖G z‖:=fun fr=>Set.disjoint_left.mp none qm ⟨fq,edge,fr⟩
    filter_upwards [near,not_frequently.mp no] with z zu nz;intro _ fz
    exact iff_of_true ⟨zu,le_of_not_gt (fun l=>nz ⟨fz,l⟩)⟩ ⟨u,edge.le⟩
  · filter_upwards [near,(ag q u).continuousAt.norm.eventually_const_lt above] with z _ az
    exact fun _ _=>iff_of_false (fun m=>not_le.mpr az m.2) (fun m=>not_le.mpr above m.2)
theorem depth_area_lower:
    ∃K:ℝ≥0∞,K≠⊤ ∧∀{F G:PhysPlane→ℂ}{U:Set PhysPlane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
      (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀{p:PhysPlane}{r h:ℝ},0<r→
      closedBall p r ⊆ U→F p=0→‖G p‖≤h→Disjoint (closedBall p r) (depthBoundary F G h)→
      ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1))≤K*B.area (closedBall p r∩depthRegion U G h):=by
  obtain ⟨K,fin,est⟩:=masked_area_lower;refine ⟨K,fin,?_⟩
  intro F G U op an ag active B p r h rp ins zero low no
  exact est op an active B rp ins zero (depthRegion_meas op ag.continuousOn h) ⟨ins (mem_closedBall_self rp.le),low⟩
    (no_front_color op ag ins no)
end EAC.ResultI.Weighted15.Divisor16
end
