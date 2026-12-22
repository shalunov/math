module
public import WeightedShellAngular16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ContDiff ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
structure RadiusLaw (n:ℕ) where
  w:Fin n→ℕ
  e:Fin n→ℕ
  a:ℕ
  L:ℕ
  ap:0<a
  lp:0<L
  deg:∀i,w i*e i=L
  p:ℂ
  eps:ℝ
  ep:0<eps
  shift:ℝ
def RadiusLaw.s (K:RadiusLaw n):Vec (n+1)→ℝ:=spatialRadius K.e K.p K.eps K.a K.L K.shift
abbrev logIm (n:ℕ):Vec (n+1)→ℝ:=logLinear timeIm
abbrev RadiusLaw.dilate (K:RadiusLaw n)(c:ℝ):Vec (n+1) ≃ₜ Vec (n+1):=motionScale K.w K.a c

theorem RadiusLaw.meas (K:RadiusLaw n):Measurable K.s:=by
  have g:Measurable (flatRadius K.e K.p K.eps K.a K.L):=measurable_of_continuousOn_compl_singleton 0 fun z (nz:z≠0)=>(flat_radius_smooth _ _ K.ep _ _ nz).continuousAt.continuousWithinAt
  exact (g.comp (continuous_iff_continuousAt.mpr (fun x=>(tail_analytic x).continuousAt)).measurable).add_const _
theorem meas_b:Measurable (timeReal (n:=n)):=Complex.continuous_re.measurable.comp (measurable_pi_apply 0)
theorem meas_l:Measurable (logIm n):=Real.measurable_log.comp timeIm.continuous.measurable

theorem shift_s (K:RadiusLaw n)(u:ℝ)(x:Vec (n+1)):K.s (motionShift n u x)=K.s x:=by simp only [RadiusLaw.s,spatialRadius,tail_shift]
theorem shift_b (u:ℝ)(x:Vec (n+1)):timeReal (motionShift n u x)=timeReal x+u:=by
  simp only [timeReal,time_shift,Complex.add_re,Complex.ofReal_re,add_comm]
theorem shift_l (u:ℝ)(x:Vec (n+1)):logIm n (motionShift n u x)=logIm n x:=by
  change Real.log (((motionShift n u x) 0).im)=Real.log ((x 0).im)
  rw [time_shift,Complex.add_im,Complex.ofReal_im,zero_add]
theorem scale_s (K:RadiusLaw n)(c:ℝ){x}(hx:x∈goodCylinder n):K.s (K.dilate c x)=K.s x+c:=
  spatial_motion _ _ _ K.ep K.a K.L K.ap K.lp K.deg K.shift c hx
theorem scale_b (K:RadiusLaw n)(c:ℝ)(x:Vec (n+1)):timeReal (K.dilate c x)=Real.exp c*timeReal x:=by
  change ((motionScale _ _ c x) 0).re=Real.exp c*(x 0).re
  rw [time_scale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
theorem scale_l (K:RadiusLaw n)(c:ℝ){x}(hx:x∈goodCylinder n):logIm n (K.dilate c x)=logIm n x+c:=
  log_motion _ _ _ hx

def RadiusLaw.moving (K:RadiusLaw n) {μ:Measure (Vec (n+1))} (ae:∀ᵐx ∂μ,x∈goodCylinder n):
    MovingShell μ K.s timeReal (logIm n) where
  T:=motionShift n
  D:=K.dilate
  mz:=K.meas.prodMk meas_b
  my:=meas_l.sub K.meas
  ty:=fun u=>ae_of_all _ fun x=>by simp only [shellY,shift_l,shift_s]
  dy:=fun u=>ae.mono fun x hx=>by simp only [shellY,scale_l K u hx,scale_s K u hx];ring
  tz:=fun u=>ae_of_all _ fun x=>by simp only [shellZ,shift_b,shift_s,timeTranslation,add_comm]
  dz:=fun u=>ae.mono fun x hx=>by simp only [shellZ,scale_s K u hx,scale_b,radialDilation]

theorem smooth_l {x:Vec (n+1)}(hx:x∈goodCylinder n):ContDiffAt ℝ ∞ (logIm n) x:=
  (Real.contDiffAt_log.mpr hx.2).comp x timeIm.contDiff.contDiffAt
theorem smooth_b (x:Vec (n+1)):ContDiffAt ℝ ∞ timeReal x:=
  Complex.reCLM.contDiff.contDiffAt.comp x (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℂ) 0).contDiff.contDiffAt
theorem affineLift (D:Vec (n+1) ≃ₜ Vec (n+1))(f:Vec (n+1)→ℝ)(k c:ℝ)
    (sm:∀x∈goodCylinder n,ContDiffAt ℝ ∞ f x)(law:∀x∈goodCylinder n,f (D x)=k*f x+c):
    AffineEigen (U:=goodCylinder n) D (lift f) k:=by
  refine ⟨fun x hx=>Complex.ofRealCLM.contDiff.contDiffAt.comp x (sm _ hx),c,fun x hx=>?_⟩
  simp only [lift,law x hx,Complex.ofReal_add,Complex.ofReal_mul]

theorem RadiusLaw.shiftEigen (K:RadiusLaw n)(u:ℝ):
    AffineEigen (U:=goodCylinder n) (motionShift n u) (lift K.s) 1 ∧
    AffineEigen (U:=goodCylinder n) (motionShift n u) (lift (logIm n)) 1 ∧
    AffineEigen (U:=goodCylinder n) (motionShift n u) (lift timeReal) 1:=by
  exact ⟨affineLift _ _ _ 0 (fun _ h=>spatial_smooth _ _ K.ep _ _ _ h) (fun x _=>by simpa using shift_s K u x),
    affineLift _ _ _ 0 (fun _ h=>smooth_l h) (fun x _=>by simpa using shift_l u x),
    affineLift _ _ _ u (fun x _=>smooth_b x) (fun x _=>by simpa using shift_b u x)⟩
theorem RadiusLaw.scaleEigen (K:RadiusLaw n)(c:ℝ):
    AffineEigen (U:=goodCylinder n) (K.dilate c) (lift K.s) 1 ∧
    AffineEigen (U:=goodCylinder n) (K.dilate c) (lift (logIm n)) 1 ∧
    AffineEigen (U:=goodCylinder n) (K.dilate c) (lift timeReal) (Real.exp c):=by
  exact ⟨affineLift _ _ _ c (fun _ h=>spatial_smooth _ _ K.ep _ _ _ h) (fun x h=>by simpa using scale_s K c h),
    affineLift _ _ _ c (fun _ h=>smooth_l h) (fun x h=>by simpa using scale_l K c h),
    affineLift _ _ _ 0 (fun x _=>smooth_b x) (fun x _=>by simpa using scale_b K c x)⟩
end EAC.ResultI.Weighted15.Shell16
end
