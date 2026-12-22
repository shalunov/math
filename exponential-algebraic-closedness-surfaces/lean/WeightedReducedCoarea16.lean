module
public import WeightedTestedCoarea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem full_reduced_coarea {F:Plane→ℂ}{U:Set Plane}(an:AnalyticOnNhd ℂ F U)(non:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)
    (B:PatchBank F (regularCurve F U))(L:Plane→L[ℂ]ℂ){χ:Plane→ℝ≥0∞}(m:Measurable χ):
    let Z:={p∈U|F p=0}
    AEMeasurable (sliceAction L Z χ) volume ∧
    (∫⁻x,χ x ∂B.densityMeasure (fun _ v=>‖L v‖^2))=∫⁻z,sliceAction L Z χ z:=by
  intro Z;obtain ⟨am,e⟩:=tested_coarea B L m
  let Q:={p∈U|F p=0∧¬smoothGerm F p}
  have c:Q.Countable:=singular_countable an non
  have null:volume (L '' Q)=0:=(c.image L).measure_zero _
  have same:sliceAction L (regularCurve F U) χ=ᵐ[volume]sliceAction L Z χ:=by
    filter_upwards [show ∀ᵐz:ℂ,z∉L '' Q from ae_iff.mpr (by simpa only [Classical.not_not,Set.ofPred_mem_eq] using null)] with z no
    have eq:regularCurve F U∩L ⁻¹' {z}=Z∩L ⁻¹' {z}:=by
      ext p;constructor
      · rintro ⟨⟨u,root,_⟩,m⟩;exact ⟨⟨u,root⟩,m⟩
      · rintro ⟨⟨u,root⟩,m⟩;refine ⟨⟨u,root,?_⟩,m⟩
        by_contra n;exact no ⟨p,⟨u,root,n⟩,m⟩
    unfold sliceAction;rw [eq]
  exact ⟨am.congr same,e.trans (lintegral_congr_ae same)⟩
end EAC.ResultI.Weighted15.Divisor16
end
