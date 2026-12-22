module
public import WeightedGraphMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15
namespace Cone
variable {e n:ℕ} {S:Set (Vec n)} {π:Vec n→L[ℂ]Vec e}

def rescale (a:ℂ)(g:Vec e→Vec n)(v:Vec e):Vec n:=a • g (a⁻¹ • v)
theorem at_scale {a:ℂ}(az:a≠0)(g:Vec e→Vec n)(u:Vec e):rescale a g (a • u)=a • g u:=by simp [rescale,smul_smul,az]

def scaleFrame (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S){u:Vec e}(F:FiberFrame S π u)(a:ℂ)(az:a≠0):FiberFrame S π (a • u):=by
  refine ⟨F.J,fun j=>rescale a (F.g j),?_⟩
  let D:=a⁻¹ • ContinuousLinearMap.id ℂ (Vec e)
  have Dv (x:Vec e):D x=a⁻¹ • x:=rfl
  have tend:Tendsto D (𝓝 (a • u)) (𝓝 u):=by simpa only [Dv,smul_smul,inv_mul_cancel₀ az,one_smul] using (D.continuous.continuousAt (x:=a • u)).tendsto
  filter_upwards [tend F.good] with v h
  refine ⟨fun j=>?_,fun j k eq=>h.2.1 ?_,?_⟩
  · exact (show AnalyticAt ℂ (fun v=>a • F.g j (D v)) v from (analyticAt_const (v:=a)).smul ((h.1 j).comp (D.analyticAt _)))
  · exact (smul_right_injective _ az) eq
  · ext x;constructor
    · intro hx
      have back:a⁻¹ • x∈S∩π ⁻¹' {a⁻¹ • v}:=⟨cone _ (inv_ne_zero az) _ hx.1,by rw [mem_preimage,mem_singleton_iff,map_smul,show π x=v from hx.2]⟩
      obtain ⟨j,vj⟩:=h.2.2 ▸ back
      refine ⟨j,?_⟩;change a • F.g j (a⁻¹ • v)=x
      change F.g j (a⁻¹ • v)=a⁻¹ • x at vj
      rw [vj,smul_smul,mul_inv_cancel₀ az,one_smul]
    · rintro ⟨j,rfl⟩
      have hit:F.g j (a⁻¹ • v)∈S∩π ⁻¹' {a⁻¹ • v}:=h.2.2 ▸ mem_range_self _
      refine ⟨cone _ az _ hit.1,?_⟩
      change π (a • F.g j (a⁻¹ • v))=v
      rw [map_smul,show π _=a⁻¹ • v from hit.2,smul_smul,mul_inv_cancel₀ az,one_smul]

theorem rescale_deriv {a:ℂ}(az:a≠0){g:Vec e→Vec n}{u:Vec e}(an:DifferentiableAt ℂ g u):
    fderiv ℂ (rescale a g) (a • u)=fderiv ℂ g u:=by
  let I:=ContinuousLinearMap.id ℂ (Vec e)
  have sub:HasFDerivAt (fun v:Vec e=>a⁻¹ • v) (a⁻¹ • I) (a • u):=(a⁻¹ • I).hasFDerivAt
  have df:HasFDerivAt g (fderiv ℂ g u) (a⁻¹ • (a • u)):=by simpa [smul_smul,az] using an.hasFDerivAt
  have full:HasFDerivAt (rescale a g) (a • (fderiv ℂ g u).comp (a⁻¹ • I)) (a • u):=by
    apply ((df.comp _ sub).const_smul a).congr_of_eventuallyEq
    exact Eventually.of_forall (fun v=>rfl)
  rw [full.fderiv];ext v j; simp [I,ContinuousLinearMap.smul_apply,smul_smul,az]

theorem trace_rescale (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(a:ℂ)(az:a≠0)
    (F G:(Vec e→Vec n)→Vec e→ℝ≥0∞)(c:ℝ≥0∞)
    (fl:∀x f g,f=ᶠ[𝓝 x]g→F f x=F g x)(gl:∀x f g,f=ᶠ[𝓝 x]g→G f x=G g x)
    (tr:∀x g,AnalyticAt ℂ g x→F (rescale a g) (a • x)=c*G g x)(u:Vec e):
    frameTrace S π F (a • u)=c*frameTrace S π G u:=by
  by_cases h:Nonempty (FiberFrame S π u)
  · obtain ⟨p⟩:=h;let q:=scaleFrame cone p a az
    rw [frameTrace_eq F fl q,frameTrace_eq G gl p,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>tr u (p.g j) (p.good.self_of_nhds.1 j))
  · have hn:¬Nonempty (FiberFrame S π (a • u)):=by
      rintro ⟨q⟩;apply h;simpa [smul_smul,az] using (show Nonempty (FiberFrame S π (a⁻¹ • (a • u))) from ⟨scaleFrame cone q a⁻¹ (inv_ne_zero az)⟩)
    simp [frameTrace,h,hn]
end Cone
end EAC.ResultI.Weighted15
end
