module
public import WeightedComponentGuard16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {n d:ℕ}
def readout (P:Fin d→BP n)(x:Vec n):Vec d:=fun i=>eval x (P i)
def PhysicalSheet (Q:Ideal A)(c:Fin n→A)(t:A)(P:Fin d→BP n)(x:Vec n):Prop:=
  ∃s:ℂ×Vec d→Vec n,s (0,readout P x)=x ∧ AnalyticAt ℂ s (0,readout P x) ∧
    ∀ᶠ w in 𝓝 (0,readout P x),readout P (s w)=w.2 ∧ (w.1=0→s w∈componentImage Q c) ∧
      ∃ω:Places A,ω t=w.1 ∧ω∘c=s w

/-- A dominant pair chosen by contact need not be the pair used to
construct the Gauss DVR. It gives new étale parameters at the SAME actual
normalized divisor; cut by a nonzero polynomial downstairs, then EVERY
remaining actual point lifts and central sheets remain on that component. -/
theorem normalized_sheet_guard (Q:Ideal A)[Q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime Q)]
    (c:Fin n→A)(t:A)(ord:Irreducible (algebraMap A (Localization.AtPrime Q) t))
    (mn:Q∈(Ideal.span {t}).minimalPrimes)(upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤d+1)
    (P:Fin d→BP n)(dom:Dominant (componentImage Q c) (readout P)):
    ∃h:BP n,h∉coordIdeal (componentImage Q c) ∧
      ∀x∈componentImage Q c,eval x h≠0→PhysicalSheet Q c t P x:=by
  let z:=aeval (R:=ℂ) c ∘ P
  let q:=Ideal.Quotient.mkₐ ℂ Q
  have ht : t∈Q:=mn.1.2 (Ideal.mem_span_singleton_self _)
  have tn:t≠0:=fun eq=>ord.ne_zero (by rw [eq,map_zero])
  have ai:=projection_independent Q c P dom
  let v:=IsScalarTower.toAlgHom ℂ (A⧸Q) Q.ResidueField
  have ri:=ai.map' (f:=v) (show Function.Injective v from Q.injective_algebraMap_quotient_residueField)
  have ind:AlgebraicIndependent ℂ (fun i=>algebraMap A Q.ResidueField (z i)):=by
    convert ri using 1;funext j;exact IsScalarTower.algebraMap_apply A (A⧸Q) Q.ResidueField _
  have et:=etale_over_parameters Q t ord ht z ind upper
  obtain ⟨g,ng,loc⟩:=places_on_window Q z t et
  obtain ⟨a,na,component⟩:=isolate_component t Q mn
  obtain ⟨D,dn,guard⟩:=projected_place_guard t tn Q ht z (g*a) (Ideal.IsPrime.mul_notMem inferInstance ng na) upper
  let h:BP n:=aeval P D
  have ev (x:Vec n):eval x h=eval (readout P x) D:=comp_aeval_apply P (aeval x) D
  have hv (ω:Places A):ω∘z=readout P (ω∘c):=funext (fun i=>comp_aeval_apply c ω (P i))
  refine ⟨h,fun mem=>dn (MvPolynomial.funext fun y=>(dom _ (poly_eval D) (fun x xs=>(ev x).symm.trans (mem x xs)) y).trans (map_zero _).symm),?_⟩
  rintro _ ⟨τ,inQ,rfl⟩ fx
  have allow:=guard τ inQ (by simpa only [hv,ev] using fx)
  rw [map_mul] at allow
  obtain ⟨s,cen,an,near⟩:=loc τ (left_ne_zero_of_mul allow)
  have base:(τ t,τ∘z)=(0,readout P (τ∘c)):=Prod.ext (inQ t ht) (hv τ)
  let S:=fun w=>s w∘c
  refine ⟨S,base ▸ funext (fun i=>cen (c i)),base ▸ analyticAt_pi_iff.mpr (fun i=>an (c i)),?_⟩
  rw [←base]
  have al:∀ᶠw in 𝓝 (τ t,τ∘z),s w a≠0:=(an a).continuousAt.eventually_ne ((cen a) ▸ right_ne_zero_of_mul allow)
  filter_upwards [near,al] with w hw ha
  obtain ⟨ω,vals,te,ze⟩:=hw
  have row:ω∘c=S w:=funext (fun i=>vals (c i))
  have hz:ω∘z=w.2:=funext ze
  refine ⟨by rw [←row,←hv,hz],fun at0=>⟨ω,component ω (te.trans at0) (vals a ▸ ha),row⟩,ω,te,row⟩
end EAC.ResultI.Weighted15
end
