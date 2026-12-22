module
public import StrictPhysicalPhase15
public import StrictGraphReturn14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Return14
variable {d n:ℕ}
theorem collapse_window (t e:ℕ→ℂ) (b:ℕ→Vec d) (w:Vec d) (ts:Tendsto t atTop (𝓝 0))
    (es:Tendsto e atTop (𝓝 0)) (bs:Tendsto b atTop (𝓝 w))
    {P:ℂ×Vec d→Prop} (near:∀ᶠ z in 𝓝 ((0:ℂ),w),P z) (K:Set (Vec d)) (cp:IsCompact K):
    ∀ᶠ j in atTop,∀z∈K,P (t j,b j+e j • z):=by
  by_contra! fail
  have get (i:ℕ):∃j≥i,∃z∈K,¬P (t j,b j+e j • z):=frequently_atTop.mp fail i
  choose j big v mem bad using get
  obtain ⟨u,_,k,mon,lim⟩:=cp.tendsto_subseq mem
  have top:Tendsto (j ∘ k) atTop atTop:=(tendsto_atTop_mono big tendsto_id).comp mon.tendsto_atTop
  have z:=((ts.comp top).prodMk_nhds ((bs.comp top).add ((es.comp top).smul lim)))
  have ev:=z.eventually (by simpa using near)
  obtain ⟨i,hi⟩:=ev.exists
  exact bad (k i) hi

def baseJac (f:ℂ×Vec d→Vec n) (z:ℂ×Vec d):Vec d→L[ℂ]Vec n:=
  (fderiv ℂ f z).comp (ContinuousLinearMap.inr ℂ ℂ (Vec d))

/-- On b_j+e_j z the base derivatives of the genuine unscaled chart are uniformly
controlled on every bounded window by joint holomorphy of the SCALED sheet. -/
theorem scaled_from_holomorphic (f:ℂ×Vec d→Vec n) (w:Vec d) (an:AnalyticAt ℂ f (0,w))
    (t e:ℕ→ℂ) (b:ℕ→Vec d) (ts:Tendsto t atTop (𝓝 0)) (es:Tendsto e atTop (𝓝 0))
    (nz:∀ᶠ j in atTop,e j≠0) (bs:Tendsto b atTop (𝓝 w)):
    ScaledDerivatives (fun j z=>(e j)⁻¹ • f (t j,z)) b e (baseJac f (0,w)):=by
  intro R rp ε ep
  have cd:ContDiffAt ℂ 1 f (0,w):=an.contDiffAt
  let M:((ℂ×Vec d)→L[ℂ]Vec n)→L[ℂ](Vec d→L[ℂ]Vec n):=
    (ContinuousLinearMap.compL ℂ (Vec d) (ℂ×Vec d) (Vec n)).flip (ContinuousLinearMap.inr ℂ ℂ (Vec d))
  have ct:ContinuousAt (baseJac f) (0,w):=M.continuous.continuousAt.comp (cd.continuousAt_fderiv one_ne_zero)
  have near:=an.eventually_analyticAt.and (ct.tendsto.eventually (ball_mem_nhds _ ep))
  filter_upwards [collapse_window t e b w ts es bs near _ (isCompact_closedBall (0:Vec d) R),nz] with j hj ne z hz
  let y:=b j+e j • z
  obtain ⟨af,bd⟩:=hj z hz
  have der:=af.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℂ) (t j) y)
  have scaled:HasFDerivAt (fun z=>(e j)⁻¹ • f (t j,z)) ((e j)⁻¹ • baseJac f (t j,y)) y:=by
    apply HasFDerivAt.congr_of_eventuallyEq (der.const_smul ((e j)⁻¹))
    exact .of_forall fun _=>rfl
  refine ⟨scaled.differentiableAt,?_⟩
  change ‖e j • fderiv ℂ _ y-_‖≤_
  rw [scaled.fderiv,smul_smul,mul_inv_cancel₀ ne,one_smul]
  exact le_of_lt (by simpa only [mem_ball,dist_eq_norm] using bd)
end EAC.ResultI.Phase15
end
