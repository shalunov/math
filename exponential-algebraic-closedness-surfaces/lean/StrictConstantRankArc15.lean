module
public import StrictAnalyticRankChart15
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Module Metric
namespace EAC.ResultI.StrictCone
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- If the complex rank is locally maximal but deficient, through the
point there passes a genuine regular holomorphic arc in the exact fibre.
No dimension theory of analytic germs is assumed. -/
theorem analytic_arc_of_rank_defect {f : E → F} {x : E} (hf : AnalyticAt ℂ f x)
    (upper : ∀ᶠ z in 𝓝 x, linearRank (fderiv ℂ f z) ≤ linearRank (fderiv ℂ f x))
    (defect : ¬ Function.Injective (fderiv ℂ f x)) :
    ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0=x ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), f (γ t)=f x := by
  let L := fderiv ℂ f x
  obtain ⟨v,zer,vn⟩ : ∃ v,L v=0 ∧ v≠0 := by
    by_contra! no
    exact defect ((injective_iff_map_eq_zero L).mpr no)
  obtain ⟨P,u,g,pinv,ag,gu,dg,eq,_⟩ := analytic_rank_coordinates hf
  let line (t : ℂ) := u+t • v
  have at0 : line 0 = u := by simp [line]
  have dl (t : ℂ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add u
  have al (t:ℂ) : AnalyticAt ℂ line t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have gnear : Tendsto g (𝓝 u) (𝓝 x) := gu ▸ ag.continuousAt.tendsto
  have near : Tendsto line (𝓝 (0:ℂ)) (𝓝 u) := at0 ▸ (al 0).continuousAt.tendsto
  let γ := g ∘ line
  have d0 : HasDerivAt γ v 0 := by
    have h := (at0.symm ▸ ag.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 (dl 0)
    rw [at0,dg] at h
    exact h
  have base : γ 0=x := (congrArg g at0).trans gu
  let h := f ∘ γ
  have hh : ∀ᶠ t in 𝓝 (0:ℂ),HasDerivAt h 0 t := by
    filter_upwards [near.eventually eq,near.eventually (gnear.eventually upper),
      near.eventually ag.eventually_analyticAt,near.eventually (gnear.eventually hf.eventually_analyticAt)] with t e hi hg hfunc
    let D := fderiv ℂ (f ∘ g) (line t)
    have loss : linearRank D ≤ linearRank (P.comp D) := by
      rw [show P.comp D = P.comp L from e.1,generalized_linearRank pinv]
      exact e.2.trans hi
    have zero : v∈(P.comp D).toLinearMap.ker := by
      change (P.comp D) v=0
      rw [e.1]; change P (L v)=0; rw [zer,map_zero]
    rw [composite_kernel loss] at zero
    have dz : D v=0 := zero
    have dh := (hfunc.differentiableAt.comp (line t) hg.differentiableAt).hasFDerivAt.comp_hasDerivAt t (dl t)
    exact dz ▸ dh
  obtain ⟨ε,pos,he⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨γ,ag.comp_of_eq (al 0) at0,base,d0.deriv ▸ vn,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) pos] with t ht
  have openB := Metric.isOpen_ball (x:= (0:ℂ)) (ε:=ε)
  have same := openB.is_const_of_fderiv_eq_zero (convex_ball (0:ℂ) ε).isPreconnected
    (fun z hz => (he hz).differentiableAt.differentiableWithinAt) (fun z hz => by
      change fderiv ℂ h z=0
      rw [← toSpanSingleton_deriv,(he hz).deriv,ContinuousLinearMap.toSpanSingleton_zero])
    ht (Metric.mem_ball_self pos)
  exact same.trans (congrArg f base)

end EAC.ResultI.StrictCone
end
