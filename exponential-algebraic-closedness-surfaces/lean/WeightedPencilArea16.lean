module
public import WeightedPriorShadow16
public import WeightedFourHermitian16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def shear (c:ℂ):Frame:=
   (show Plane≃ₗ[ℂ]Plane from {
     toFun:=fun p=>(p.1-c*p.2,p.2)
     invFun:=fun p=>(p.1+c*p.2,p.2)
     left_inv:=fun p=>by ext <;>simp
     right_inv:=fun p=>by ext <;>simp
     map_add':=fun p q=>by apply Prod.ext <;>simp <;>ring
     map_smul':=fun a p=>by apply Prod.ext <;>simp [smul_eq_mul] <;>ring}).toContinuousLinearEquiv
@[simp] theorem shear_read (c:ℂ)(v:Plane):readProjection (shear c) v=read c v:=rfl
theorem two_slopes (c:ℂ):∃K:ℝ,0<K ∧ ∀v:Plane,‖v‖^2≤K*(‖read c v‖^2+‖read (c+1) v‖^2):=by
  let K:=2*(‖c‖+1)^2;have kp:0<K:=by dsimp [K];positivity
  refine ⟨K,kp,?_⟩;intro v
  let u:=read c v;let b:=read (c+1) v
  have d:v.2=b-u:=by dsimp [b,u,read];ring
  have r:v.1=u-c*v.2:=by dsimp [u,read];ring
  have y:‖v.2‖≤‖u‖+‖b‖:=(congrArg norm d).le.trans ((norm_sub_le ..).trans_eq (add_comm ..))
  have x:‖v.1‖≤(‖c‖+1)*(‖u‖+‖b‖):=calc
    _≤‖u‖+‖c*v.2‖:=(congrArg norm r).le.trans (norm_sub_le ..)
    _≤_:=by rw [norm_mul];nlinarith [mul_le_mul_of_nonneg_left y (norm_nonneg c),norm_nonneg b]
  have w:‖v‖≤(‖c‖+1)*(‖u‖+‖b‖):=by rw [Prod.norm_def];exact max_le x (y.trans (by nlinarith [mul_nonneg (norm_nonneg c) (add_nonneg (norm_nonneg u) (norm_nonneg b))]))
  have z: (‖u‖+‖b‖)^2≤2*(‖u‖^2+‖b‖^2):=by nlinarith [sq_nonneg (‖u‖-‖b‖)]
  calc _≤((‖c‖+1)*(‖u‖+‖b‖))^2:=by gcongr
       _≤_:=by rw [mul_pow];dsimp only [K];nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg (‖c‖+1))]
theorem density_two_area {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(c:ℂ):
    ∃K:ℝ,0<K ∧∀T:Set Plane,MeasurableSet T→B.area T≤ENNReal.ofReal K*
       ((B.densityMeasure (fun _ v=>‖read c v‖^2)) T+(B.densityMeasure (fun _ v=>‖read (c+1) v‖^2)) T):=by
  obtain ⟨K,kp,est⟩:=two_slopes c
  refine ⟨K,kp,?_⟩;intro T tm
  let L (d:ℂ):SurfaceDensity:=fun _ v=>‖read d v‖^2
  let W(d:ℂ):=B.readL (fun q v=>T.indicator (fun _=>L d q v) q)
  have me d: AEMeasurable (fun x=>ENNReal.ofReal (W d x)) B.paramVolume:=by
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    let M:SurfaceDensity:=fun q v=>T.indicator (fun _=>L d q v) q
    apply (B.meas_physical (L:=M) ?_).aemeasurable
    have m:Measurable (fun q:Plane×Plane=>L d q.1 q.2):=(continuous_snd.fst.add (continuous_const.mul continuous_snd.snd)).norm.measurable.pow_const 2
    exact (show uncurry M=(fun q:Plane×Plane=>if q.1∈T then L d q.1 q.2 else 0) from rfl) ▸ m.ite (measurable_fst tm) measurable_const
  rw [PatchBank.area,clipped_density B tm,clipped_density B tm,clipped_density B tm,←lintegral_add_left' (me c),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro x
  by_cases m:B.point x∈T
  · dsimp only [W,L,PatchBank.readL];simp only [indicator_of_mem m]
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul kp.le]
    exact ENNReal.ofReal_le_ofReal (est (B.vel x))
  · simp [W,L,PatchBank.readL,m]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
