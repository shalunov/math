module
public import StrictAnalyticSplit15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Elementary constant-rank coordinates, obtained by the square analytic
inverse theorem even when f is rectangular and its rank is deficient. -/
theorem analytic_rank_coordinates {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) :
    ∃ (P : F →L[ℂ] E) (u : E) (g : E → E),
      (∀ v,fderiv ℂ f x (P (fderiv ℂ f x v))=fderiv ℂ f x v) ∧
      AnalyticAt ℂ g u ∧ g u=x ∧ fderiv ℂ g u=ContinuousLinearMap.id ℂ E ∧
      (∀ᶠ z in 𝓝 u, P.comp (fderiv ℂ (f ∘ g) z)=P.comp (fderiv ℂ f x) ∧
        linearRank (fderiv ℂ (f ∘ g) z) ≤ linearRank (fderiv ℂ f (g z))) ∧
      ∀ᶠ t in 𝓝 x,linearRank (fderiv ℂ f x) ≤ linearRank (fderiv ℂ f t) := by
  let L := fderiv ℂ f x
  obtain ⟨P,one,two⟩ := generalized_inverse L
  let D := P.comp L
  let T (v:E) := v+P (f v)-D v
  have ha : AnalyticAt ℂ T x := (analyticAt_id.add ((P.analyticAt _).comp hf)).sub (D.analyticAt _)
  have dT : HasFDerivAt T (ContinuousLinearMap.id ℂ E) x := by
    have a := ((hasFDerivAt_id x).add (P.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt)).sub D.hasFDerivAt
    simpa only [T,D,L,Pi.sub_def,Pi.add_def,Function.comp_def,id_eq,add_sub_cancel_right] using a
  obtain ⟨g,ag,left,right⟩ := analytic_inverse_germ ha
    (dT.fderiv.symm ▸ (Function.injective_id : Function.Injective (id : E→E)))
  let u := T x
  have hx : g u=x := left.self_of_nhds
  have hd : fderiv ℂ g u=ContinuousLinearMap.id ℂ E := by
    have h := ag.differentiableAt.hasFDerivAt.comp x dT
    have e := h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq left)
    simpa only [ContinuousLinearMap.comp_id] using e
  have gnear : Tendsto g (𝓝 u) (𝓝 x) := hx ▸ ag.continuousAt.tendsto
  have projected : (fun z => P ((f ∘ g) z)) =ᶠ[𝓝 u] fun z => D z := by
    filter_upwards [right] with z hz
    change P (f (g z)) = D z
    calc
      _ = D (T (g z)) := by
        change _ = D (_ + _ - _)
        rw [map_sub,map_add]
        change _ = P (L (g z)) + P (L (P (f (g z)))) - P (L (P (L (g z))))
        rw [two,two]
        abel
      _ = _ := congrArg D hz
  have near : ∀ᶠ z in 𝓝 u,P.comp (fderiv ℂ (f ∘ g) z)=D ∧
        linearRank (fderiv ℂ (f ∘ g) z) ≤ linearRank (fderiv ℂ f (g z)) := by
    filter_upwards [projected.eventuallyEq_nhds,ag.eventually_analyticAt,gnear.eventually hf.eventually_analyticAt]
      with z eq zg zf
    have h := zf.differentiableAt.hasFDerivAt.comp z zg.differentiableAt.hasFDerivAt
    exact ⟨(P.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).unique
      (D.hasFDerivAt.congr_of_eventuallyEq eq), h.fderiv ▸ linearRank_comp_le _ _⟩
  refine ⟨P,u,g,one,ag,hx,hd,near,?_⟩
  filter_upwards [left,ha.continuousAt.tendsto.eventually near] with t ht h
  have rk : linearRank (P.comp (fderiv ℂ (f ∘ g) (T t))) ≤ linearRank (fderiv ℂ (f ∘ g) (T t)) := by
    change finrank ℂ ((P.toLinearMap.comp _).range) ≤ _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  rw [h.1,generalized_linearRank one] at rk
  have hr := h.2
  rw [ht] at hr
  exact rk.trans hr

end EAC.ResultI.StrictCone
end
