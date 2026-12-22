module
public import WeightedAmbientBranchMass16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- A smooth complex-curve graph in the true two-dimensional ambient cannot
silently parameterize a component on which the defining equation is identically zero. -/
theorem active_graph {F:PhysPlane→ℂ}{p:PhysPlane}{γ:ℂ→PhysPlane}{τ:PhysPlane→ℂ}
    (aγ:AnalyticAt ℂ γ (τ p))(aτ:AnalyticAt ℂ τ p)
    (graph:∀ᶠu in 𝓝 p,F u=0→γ (τ u)=u):¬F=ᶠ[𝓝 p]0:=by
  intro bad
  have eq:(γ ∘ τ)=ᶠ[𝓝 p] id:=by
    filter_upwards [graph,bad] with u hu h;exact hu h
  have der:=eq.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp p aγ.differentiableAt aτ.differentiableAt,fderiv_id] at der
  have inj:Function.Injective (fderiv ℂ τ p):=by
    intro u v h
    have e:=congrArg (fderiv ℂ γ (τ p)) h
    change ((fderiv ℂ γ (τ p)).comp (fderiv ℂ τ p)) u=((fderiv ℂ γ (τ p)).comp (fderiv ℂ τ p)) v at e
    rw [der] at e;exact e
  have le:=LinearMap.finrank_le_finrank_of_injective (f:=(fderiv ℂ τ p).toLinearMap) inj
  simp [PhysPlane,Module.finrank_prod] at le
/-- Original untrimmed normalized branch mass at an actual ambient point.
The finite sum is over all branches, assigning weight zero to identical ones. -/
def ambientMass (F G:PhysPlane→ℂ)(p:PhysPlane):ℕ:=
  if h:Nonempty (PointNormalization F p) then h.some.mass G else 0
theorem normalized_targets {g:ℕ}(F G:PhysPlane→ℂ)(γ:Fin g→ℂ→PhysPlane)(τ:Fin g→PhysPlane→ℂ)(r:Fin g→ℝ)(N:ℕ)
    (many:∀i,(N:ℤ)≤∑ᶠs,divisor (G∘γ i) (closedBall 0 (r i)) s)
    (test:∀i,AnalyticOnNhd ℂ (G∘γ i) (closedBall 0 (r i)))
    (qual:Fin g→PhysPlane→Prop)
    (chart:∀i s,s∈(divisor (G∘γ i) (closedBall 0 (r i))).support→
      let p:=γ i s;τ i p=s ∧qual i p ∧ F p=0 ∧AnalyticAt ℂ F p ∧
      AnalyticAt ℂ (τ i) p ∧AnalyticAt ℂ (γ i) s ∧∀ᶠu in 𝓝 p,F u=0→γ i (τ i u)=u):
    ∃l:ℕ,∃y:Fin l→PhysPlane,Function.Injective y ∧(∀j,∃i s,s∈(divisor (G∘γ i) (closedBall 0 (r i))).support ∧γ i s=y j) ∧
      ∃inc:Fin g→Fin l→Bool,(∀i,joint_count N (ambientMass F G ∘ y) (inc i)) ∧∀i j,inc i j=true→qual i (y j):=by
  apply canonical_target_bank _ _ _ many γ τ _ qual
  intro i s hs;obtain ⟨free,ok,hit,fa,ta,ga,gr⟩:=chart i s hs
  have ga':AnalyticAt ℂ (γ i) (τ i (γ i s)):=by rw [free];exact ga
  have nz:=active_graph ga' ta gr
  have nrm:=point_normalization fa hit nz
  refine ⟨free,ok,?_⟩;rw [ambientMass,dif_pos nrm]
  exact nrm.some.divisor_le_mass (γ i) (τ i) ta gr G s ((divisor (G∘γ i) _).supportWithinDomain hs) free (test i)
end EAC.ResultI.Weighted15.Divisor16
end
