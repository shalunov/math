module
public import WeightedActualNormalizedBank16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- A normalized projection with its *actual transverse axis* retained.
The punctured-chart totality in DiscAtlas alone excludes no entire vertical component. -/
structure FullPointNormalization (F:PhysPlane→ℂ)(p:PhysPlane) extends PointNormalization F p where
  analytic : AnalyticAt ℂ F p
  zero : F p=0
  transverse : ¬(fun z:ℂ=>F (lineFrame p dir (0,z)))=ᶠ[𝓝 0] (0:ℂ→ℂ)
theorem full_point_normalization {F:PhysPlane→ℂ}{p:PhysPlane}(an:AnalyticAt ℂ F p)(zero:F p=0)
    (non:¬F=ᶠ[𝓝 p]0):Nonempty (FullPointNormalization F p):=by
  obtain ⟨v,vn,vert⟩:=transverse_line an zero non
  have pivot:lineFrame p v (0,0)=p:=by simp [lineFrame]
  have tr:¬(fun z:ℂ=>F (lineFrame p v (0,z)))=ᶠ[𝓝 0] (0:ℂ→ℂ):=by
    simpa only [lineFrame,zero_smul,add_zero] using vert
  have ex:Nonempty (DiscAtlas (F∘framedHomeo p v vn) 0 0):=by
    apply original_disc_atlas
    · exact (pivot ▸ an).comp (lineFrame_analytic p v (0,0))
    · change F (lineFrame p v (0,0))=0;rw [pivot,zero]
    · exact tr
  exact ⟨⟨⟨v,vn,ex.some⟩,an,zero,tr⟩⟩
def fullMass (F G:PhysPlane→ℂ)(p:PhysPlane):ℕ:=
  if h:Nonempty (FullPointNormalization F p) then h.some.toPointNormalization.mass G else 0
def fullRegionMass (F G:PhysPlane→ℂ)(U:Set PhysPlane):ℝ≥0∞:=∑'v:U,(fullMass F G v.val:ℝ≥0∞)
def fullTestedMass (F G:PhysPlane→ℂ)(χ:PhysPlane→ℝ≥0∞):ℝ≥0∞:=
  ∑'p:PhysPlane,χ p*(fullMass F G p:ℝ≥0∞)
end EAC.ResultI.Weighted15.Divisor16
end
