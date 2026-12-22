module
public import WeightedPrescribedCycle15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S T:Set (Vec n)} {π ρ:Vec n→Vec e} {u:Vec e}

/-- Exact transport of *all* branches, not merely a branch selected at a
single point. Both the ambient and projection variables may change. -/
def FiberFrame.transport (F:FiberFrame S π u) (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e)
    (mem:∀x,X x∈T↔x∈S) (sq:∀x∈S,ρ (X x)=U (π x)):FiberFrame T ρ (U u) where
  J:=F.J
  g:=fun i v=>X (F.g i (U.symm v))
  good:=by
    have good:∀ᶠ v in 𝓝 (U u),(∀i,AnalyticAt ℂ (F.g i) (U.symm v)) ∧ Function.Injective (fun i=>F.g i (U.symm v)) ∧
        S∩π ⁻¹' {U.symm v}=range (fun i=>F.g i (U.symm v)):=by
      have tend:Tendsto U.symm (𝓝 (U u)) (𝓝 u):=by simpa only [U.symm_apply_apply] using (U.symm.continuousAt (x:=U u)).tendsto
      exact tend.eventually F.good
    filter_upwards [good] with v hv
    refine ⟨fun i=>(X.toContinuousLinearMap.analyticAt _).comp ((hv.1 i).comp (U.symm.toContinuousLinearMap.analyticAt _)),X.injective.comp hv.2.1,?_⟩
    ext x;constructor
    · rintro ⟨xt,(eq:ρ x=v)⟩
      have xs:X.symm x∈S:=(mem _).mp (by simpa using xt)
      have curr:X.symm x∈S∩π ⁻¹' {U.symm v}:=by
        refine ⟨xs,U.injective ?_⟩
        rw [←sq _ xs,X.apply_symm_apply,eq,U.apply_symm_apply]
      rw [hv.2.2] at curr;obtain ⟨i,hi⟩:=curr
      exact ⟨i,(congrArg X hi).trans (X.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      have g:F.g i (U.symm v)∈S∩π ⁻¹' {U.symm v}:=by rw [hv.2.2];exact ⟨i,rfl⟩
      exact ⟨(mem _).mpr g.1,(sq _ g.1).trans ((congrArg U g.2).trans (U.apply_symm_apply _))⟩

theorem frame_ne_transport (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e)
    (mem:∀x,X x∈T↔x∈S) (sq:∀x∈S,ρ (X x)=U (π x)):
    Nonempty (FiberFrame S π u) ↔ Nonempty (FiberFrame T ρ (U u)):=by
  constructor
  · rintro ⟨F⟩;exact ⟨F.transport X U mem sq⟩
  rintro ⟨G⟩
  have mem' (y:Vec n):X.symm y∈S↔y∈T:=by simpa using (mem (X.symm y)).symm
  have sq' (y:Vec n) (ht:y∈T):π (X.symm y)=U.symm (ρ y):=by
    apply U.injective;rw [←sq _ ((mem' y).mpr ht),X.apply_symm_apply,U.apply_symm_apply]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using (show Nonempty (FiberFrame S π (U.symm (U u))) from ⟨G.transport X.symm U.symm mem' sq'⟩)
end EAC.ResultI.Weighted15
end
