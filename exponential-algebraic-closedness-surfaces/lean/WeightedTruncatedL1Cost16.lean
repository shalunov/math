module
public import WeightedIntrinsicTruncation16
@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem spatial_levi_bound {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ):
    ∃k:ℝ,0≤k∧∀q v,|curveLevi χ q v|≤k*‖v‖^2:=by
  have d:Continuous (fderiv ℝ (fderiv ℝ χ)):=(sc.fderiv_right (m:=1) (by decide)).continuous_fderiv one_ne_zero
  have t:Continuous (fun x:Plane×Plane=>Complex.I • x.2):=continuous_snd.const_smul Complex.I
  have c:Continuous (uncurry (curveLevi χ)):=(((d.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).add ((((d.comp continuous_fst).clm_apply t).clm_apply t))
  obtain ⟨k,bd⟩:=(hc.prod (isCompact_closedBall (0:Plane) 1)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max k 0,le_max_right ..,?_⟩;intro q v
  by_cases qm:q∈tsupport χ
  · by_cases vz:v=0
    · subst v;simp [curveLevi]
    · let a:ℂ:=(‖v‖:ℂ)
      have nz:a≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr vz)
      have na:‖a‖=‖v‖:=Complex.norm_real .. |>.trans (abs_of_nonneg (norm_nonneg _))
      let u:=a⁻¹ • v
      have nu:‖u‖=1:=by unfold u;rw [norm_smul,norm_inv,na,inv_mul_cancel₀ (norm_ne_zero_iff.mpr vz)]
      have he:=bd (q,u) ⟨qm,by rw [mem_closedBall,dist_zero_right,nu]⟩
      have mv:a • u=v:=smul_inv_smul₀ nz v
      have val:=levi_weight χ q u a
      rw [mv,na] at val
      rw [val,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right ((show |curveLevi χ q u|≤k from he).trans (le_max_left ..)) (sq_nonneg _)
  · rw [levi_off qm,abs_zero];exact mul_nonneg (le_max_right ..) (sq_nonneg _)
theorem PatchBank.excess_bound {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S){E T:Set Plane}
    (em:MeasurableSet E)(tm:MeasurableSet T){χ:Plane→ℝ}(sub:tsupport χ⊆T)
    {k d γ:ℝ}(kp:0≤k)(dp:0≤d)(gp:0≤γ)(bd:∀q v,|curveLevi χ q v|≤k*‖v‖^2)
    (u z:Plane→ℝ)(near:∀p∈S∩T,p∉E→|u p-z p|≤d)(far:∀p∈S∩T,|u p-z p|≤γ):
    (∫⁻x,ENNReal.ofReal |(u (B.point x)-z (B.point x))*curveLevi χ (B.point x) (B.vel x)| ∂B.paramVolume)≤
    ENNReal.ofReal (d*k)*B.area T+ENNReal.ofReal (γ*k)*B.area E:=by
  let W:SurfaceDensity:=fun _ v=>‖v‖^2
  let cost(R:Set Plane)(x:PatchBank.ParamSpace):ℝ≥0∞:=R.indicator (fun _=>ENNReal.ofReal (B.readL W x)) (B.point x)
  have acts(R:Set Plane)(rm:MeasurableSet R):(∫⁻x,cost R x ∂B.paramVolume)=B.area R:=B.region_action W rm
  have mR(R:Set Plane)(rm:MeasurableSet R):AEMeasurable (cost R) B.paramVolume:=by
    rw [PatchBank.paramVolume,aemeasurable_sum_measure_iff];intro i
    apply (measurableEmbedding_prodMk_left (β:=ℂ) i).aemeasurable_map_iff.mpr
    let J:=B.piece i∩(B.C i).φ ⁻¹' R
    have jm:MeasurableSet J:=meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) rm
    have dm:AEMeasurable (fun x:ℂ=>ENNReal.ofReal (‖deriv (B.C i).φ x‖^2)) (volume.restrict (B.piece i)):=
      (ENNReal.measurable_ofReal.comp_aemeasurable (((B.C i).φa.deriv.continuousOn.mono inter_subset_left).aemeasurable (B.pm i)|>.norm.pow_const 2))
    apply (dm.indicator jm).congr
    filter_upwards [self_mem_ae_restrict (B.pm i)] with x hx
    change J.indicator _ x=R.indicator (fun _=>ENNReal.ofReal (B.readL W (i,x))) ((B.C i).φ x)
    by_cases e:(B.C i).φ x∈R
    · have j:x∈J:=⟨hx,e⟩;simp only [indicator_of_mem j];rw [indicator_of_mem e];rfl
    · have j:x∉J:=fun h=>e h.2;rw [indicator_of_notMem j];rw [indicator_of_notMem e]
  calc _≤∫⁻x,ENNReal.ofReal (d*k)*cost T x+ENNReal.ofReal (γ*k)*cost E x ∂B.paramVolume:=by
          apply lintegral_mono_ae;filter_upwards [B.volume_mem] with x xm
          have inc:B.P x.1⊆S:=(subset_iUnion B.P x.1).trans B.total.subset
          have ms:B.point x∈S:=inc xm.2
          by_cases t:B.point x∈T
          · by_cases e:B.point x∈E
            · apply le_add_left
              change _≤ENNReal.ofReal (γ*k)*E.indicator _ (B.point x)
              rw [indicator_of_mem e,←ENNReal.ofReal_mul (mul_nonneg gp kp)]
              apply ENNReal.ofReal_le_ofReal
              change _≤γ*k*‖B.vel x‖^2
              rw [abs_mul,mul_assoc];exact mul_le_mul (far _ ⟨ms,t⟩) (bd _ _) (abs_nonneg _) gp
            · apply le_add_right
              change _≤ENNReal.ofReal (d*k)*T.indicator _ (B.point x)
              rw [indicator_of_mem t,←ENNReal.ofReal_mul (mul_nonneg dp kp)]
              apply ENNReal.ofReal_le_ofReal
              change _≤d*k*‖B.vel x‖^2
              rw [abs_mul,mul_assoc];exact mul_le_mul (near _ ⟨ms,t⟩ e) (bd _ _) (abs_nonneg _) dp
          · have hz:=levi_off (fun h=>t (sub h)) (B.vel x)
            simp only [hz,mul_zero,abs_zero,ENNReal.ofReal_zero];exact bot_le
       _=_:=by rw [lintegral_add_left' (f:=fun x=>ENNReal.ofReal (d*k)*cost T x) (aemeasurable_const.mul (mR T tm)),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,acts T tm,acts E em]
end EAC.ResultI.Weighted15.Divisor16
end
