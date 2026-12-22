module
public import StrictOriginalCutPlane16
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
def CoordinatesAt.read (C:CoordinatesAt F b):WeightCone (n-B.h)→ₗ[ℝ]WeightCone 2:=
  LinearMap.pi (fun i=>LinearMap.proj (C.e i).val)
def CoordinatesAt.res (C:CoordinatesAt F b):Vec 2→Vec (n-B.h):=
  (integralRows F.S) ∘ L.S ∘ C.G ∘ boundaryInclusion 2
def CoordinatesAt.J (C:CoordinatesAt F b):WeightCone 2→ₗ[ℝ]WeightCone (n-B.h):=
  realInput (fderiv ℂ C.res (imagCenter C.v))
def CoordinatesAt.N (C:CoordinatesAt F b):WeightCone (n-B.h)→ₗ[ℝ]WeightCone (n-B.h):=
  LinearMap.id-C.J.comp C.read

theorem CoordinatesAt.derivative (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    (∀u,C.read (C.J u)=u) ∧ (∀u,∃v,C.J u=realRows F.S (L.DAt b v)) ∧
    (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0):=by
  let cv:=imagCenter C.v
  let g:=C.G ∘ boundaryInclusion 2
  have G:AnalyticAt ℂ g cv:=(show AnalyticAt ℂ C.G (boundaryInclusion 2 cv) from C.analyticG).comp ((boundaryInclusion 2).analyticAt cv)
  have gv:g cv=center b:=C.atv
  have rs:AnalyticAt ℂ C.res cv:=((integralRows F.S).toContinuousLinearMap.analyticAt _).comp (((show AnalyticAt ℂ L.S (g cv) from gv.symm ▸ an)).comp G)
  let sel:Vec (n-B.h)→L[ℂ]Vec 2:=ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (C.e i).val)
  have rt:Tendsto (boundaryInclusion 2) (𝓝 cv) (𝓝 (center C.v)):=(boundaryInclusion 2).continuous.continuousAt
  have sc:(sel ∘ C.res)=ᶠ[𝓝 cv] id:=by
    filter_upwards [rt.eventually C.right] with z eq
    exact congrArg Fin.tail eq.1
  have de:sel.comp (fderiv ℂ C.res cv)=ContinuousLinearMap.id ℂ (Vec 2):=
    ((sel.hasFDerivAt.comp cv rs.differentiableAt.hasFDerivAt).congr_of_eventuallyEq sc.symm).unique (hasFDerivAt_id _)
  refine ⟨fun u=>?_,?_,?_⟩
  · funext i
    exact congrArg Complex.re (congrFun (DFunLike.congr_fun de (liftWeight u)) i)
  · let p:=tailMap 2 ∘ g
    let s:=L.S ∘ boundaryInclusion 2
    have pv:p cv=imagCenter b:=congrArg Fin.tail gv
    have ap:AnalyticAt ℂ p cv:=((tailMap 2).analyticAt _).comp G
    have sa:AnalyticAt ℂ s (p cv):=pv.symm ▸ (show AnalyticAt ℂ L.S (boundaryInclusion 2 (imagCenter b)) from an).comp ((boundaryInclusion 2).analyticAt _)
    have gp:g=ᶠ[𝓝 cv] (fun z=>boundaryInclusion 2 (p z)):=by
      filter_upwards [rt.eventually C.right] with z h;exact (clip_eq (h.2.trans (boundaryInclusion_head z))).symm
    have cp:C.res=ᶠ[𝓝 cv] (integralRows F.S) ∘ s ∘ p:=gp.mono fun z eq=>congrArg (fun z=>integralRows F.S (L.S z)) eq
    have dg:fderiv ℂ C.res cv=(integralRows F.S).toContinuousLinearMap.comp ((fderiv ℂ s (imagCenter b)).comp (fderiv ℂ p cv)):=by
      rw [←pv];exact (((integralRows F.S).toContinuousLinearMap.hasFDerivAt.comp cv
        (sa.differentiableAt.hasFDerivAt.comp cv ap.differentiableAt.hasFDerivAt)).congr_of_eventuallyEq cp).fderiv
    have real:∀ᶠw in 𝓝 C.v,realVector (p (imagCenter w))=0:=by
      filter_upwards [C.imag] with w eq
      change realVector ((tailMap 2) (C.G (center w)))=0
      rw [eq];funext i;change (imagScalar (C.h w i)).re=0;simp [imagScalar]
    have pr:=re_center_deriv ap real
    intro u;let v:=realInput (fderiv ℂ p cv) u
    have ev:fderiv ℂ p cv (liftWeight u)=liftWeight v:=by
      funext i;apply Complex.ext
      · rfl
      · simpa [liftWeight] using pr u i
    refine ⟨v,?_⟩
    change realVector (fderiv ℂ C.res cv (liftWeight u))=realRows F.S (realVector (fderiv ℂ s (imagCenter b) (liftWeight v)))
    rw [dg,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ev,Ordinary16.rows_re];rfl
  intro i
  let h:Vec (n-B.h)→L[ℂ]Vec 1:=ContinuousLinearMap.pi (fun _=>ContinuousLinearMap.proj i.val)
  have an':AnalyticAt ℂ (h ∘ C.res) cv:=(h.analyticAt _).comp rs
  have pu:∀ᶠw in 𝓝 C.v,realVector (h (C.res (imagCenter w)))=0:=by
    filter_upwards [C.slow] with w eq;funext j
    have s:=eq i;rw [Ordinary16.rows_re] at s;exact s
  have en:=re_center_deriv an' pu
  have ed:fderiv ℂ (h ∘ C.res) cv=h.comp (fderiv ℂ C.res cv):=(h.hasFDerivAt.comp cv rs.differentiableAt.hasFDerivAt).fderiv
  intro u;have eq:=en u 0;change (fderiv ℂ (h∘C.res) cv _ 0).im=0 at eq;rw [ed] at eq;exact eq
end EAC.ResultI.StrictCone.OrdLift16
end
