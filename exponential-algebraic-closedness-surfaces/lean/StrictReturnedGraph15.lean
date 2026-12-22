module
public import StrictAnalyticReturn15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Return14
variable {d n a:ℕ}
def realTranslation (x:Vec n):Vec n:=fun i=>(x i).re
theorem scale_angle (x:Vec n):scale (angle (fun i=>(x i).im))=expo (x-realTranslation x):=by
  funext i
  simp only [scale,angle,circleVal,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,expo,Pi.sub_apply,realTranslation]
  congr 1
  have pos:2*Real.pi≠0:=by positivity
  rw [show 2*Real.pi*((x i).im/(2*Real.pi))=(x i).im by field_simp]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
theorem continuous_scale:Continuous (scale (n:=n)):=by
  apply continuous_pi;intro i
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp (continuous_apply i)

theorem scaled_graph_return (f:ℂ×Vec d→Vec n) (w:Vec d) (an:AnalyticAt ℂ f (0,w))
    (t e:ℕ→ℂ) (b:ℕ→Vec d) (ts:Tendsto t atTop (𝓝 0)) (es:Tendsto e atTop (𝓝 0))
    (nz:∀ᶠ j in atTop,e j≠0) (bs:Tendsto b atTop (𝓝 w))
    (p:ℂ×Vec d→Vec n) (agree:∀ᶠ v in 𝓝 ((0:ℂ),w),∀j,v.1=t j→e j≠0→p v=(e j)⁻¹ • f v)
    (θ:Tor n) (ph:Tendsto (fun j=>angle (fun i=>(p (t j,b j) i).im)) atTop (𝓝 θ))
    (K:Set (Vec d)) (cp:IsCompact K):
    TendstoUniformlyOn (fun j z=>expo (p (t j,b j+e j • z)-realTranslation (p (t j,b j))))
      (fun z i=>scale θ i*Complex.exp (baseJac f (0,w) z i)) atTop K:=by
  let γ (j:ℕ) (z:Vec d):Vec n :=(e j)⁻¹ • f (t j,z)
  have equal:∀ᶠ j in atTop,p (t j,b j) = γ j (b j):=by
    filter_upwards [(ts.prodMk_nhds bs).eventually agree,nz] with j hj ne
    exact hj j rfl ne
  have central:Tendsto (fun j=>expo (γ j (b j)-realTranslation (p (t j,b j)))) atTop (𝓝 (scale θ)):=by
    apply (continuous_scale.continuousAt.tendsto.comp ph).congr'
    filter_upwards [equal] with j ej
    change scale (angle (fun i=>(p (t j,b j) i).im))=_
    rw [scale_angle,←ej]
  have top:=exponential_graph_return γ b e (fun j=>realTranslation (p (t j,b j))) (scale θ) (baseJac f (0,w))
    (scaled_from_holomorphic f w an t e b ts es nz bs) central K cp
  apply Metric.tendstoUniformlyOn_iff.mpr;intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp top ε ep,collapse_window t e b w ts es bs agree K cp,nz] with j hj ag ne z hz
  have eq:p (t j,b j+e j • z)=γ j (b j+e j • z):=ag z hz j rfl ne
  rw [eq];exact hj z hz
end EAC.ResultI.Phase15
end
