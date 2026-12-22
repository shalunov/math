module
public import ECCountTameAtlasArea16
public import WeightedFramedDiscs16
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
variable {f:ℂ→ℂ} {S:Set ℂ}
theorem regular_level_null {c:ℝ} (an:∀z∈S,AnalyticAt ℂ f z)
    (reg:∀z∈S,deriv f z≠0)(eq:∀z∈S,‖f z‖=c):volume S=0:=by
  apply measure_null_of_locally_null
  intro z hz
  have sd:HasStrictDerivAt f (deriv f z) z:=(an z hz).hasStrictDerivAt
  let g:=sd.localInverse f (deriv f z) z (reg z hz)
  have iv:∀ᶠu in 𝓝 z,g (f u)=u:=sd.eventually_left_inverse _
  let V:=S ∩ {u|∀ᶠv in 𝓝 u,g (f v)=v}
  refine ⟨V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds iv.eventually_nhds),?_⟩
  have fv:volume (f '' V)=0:=measure_mono_null (fun _ ⟨u,hu,e⟩=>e ▸ (show f u∈sphere 0 c by simpa [mem_sphere,dist_zero_right] using eq u hu.1)) (Measure.addHaar_sphere volume (0:ℂ) c)
  have dg:DifferentiableOn ℝ g (f '' V):=by
    rintro _ ⟨u,hu,rfl⟩
    exact (((an u hu.1).hasStrictDerivAt.to_local_left_inverse (reg u hu.1) hu.2).hasDerivAt.differentiableAt.restrictScalars ℝ).differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume dg fv)
  intro u hu;exact ⟨f u,mem_image_of_mem _ hu,hu.2.self_of_nhds⟩

theorem nonflat_level_null {c:ℝ} (an:∀z∈S,AnalyticAt ℂ f z)
    (live:∀z∈S,¬ f=ᶠ[𝓝 z] fun _=>f z)(eq:∀z∈S,‖f z‖=c):volume S=0:=by
  let C:=S ∩ {z|deriv f z=0}
  have hc:volume C=0:=by
    apply measure_null_of_locally_null;intro z hz
    obtain a|isol:=(an z hz.1).deriv.eventually_eq_zero_or_eventually_ne_zero
    · obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (a.and (an z hz.1).eventually_analyticAt)
      exfalso;apply live z hz.1
      filter_upwards [ball_mem_nhds z rp] with y hy
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
        (fun u hu=>(sub hu).2.differentiableAt.differentiableWithinAt) (fun u hu=>(sub hu).1) hy (mem_ball_self rp)
    · refine ⟨{z},?_,measure_singleton z⟩
      have loc:=eventually_nhdsWithin_iff.mp isol
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds loc] with y hy h
      by_contra no;exact (h no) hy.2
  have rg:volume (S\C)=0:=regular_level_null (fun z hz=>an z hz.1) (fun _ hz e=>hz.2 ⟨hz.1,e⟩) (fun z hz=>eq z hz.1)
  exact measure_mono_null (show S⊆C∪(S\C) by intro z hz;by_cases h:z∈C;exact Or.inl h;exact Or.inr ⟨hz,h⟩) (measure_union_null hc rg)
end EAC.ResultI.Weighted15.BoundaryNet
end
