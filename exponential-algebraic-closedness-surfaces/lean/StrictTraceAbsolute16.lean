module
public import StrictTraceCut16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
variable {d n m:ℕ}
def markCut (e:ℝ) (D:Rows m d) (a:Fin m→Vec d→ℂ) (x:Vec d):ℂ:=
  wholeCut e (fun i=>chartMonomial D a i x)

theorem mark_eventually_flat (g:Fin m→Vec d→ℂ) (t:Vec d) (nz:∀i,g i t≠0)
    (cont:∀i,ContinuousAt (g i) t):∀ᶠ e:ℝ in 𝓝[>] 0,(fun x=>wholeCut e (fun i=>g i x))=ᶠ[𝓝 t] fun _=>1:=by
  have small:∀ᶠ e:ℝ in 𝓝[>] 0,∀i,e<‖g i t‖/2:=eventually_all.mpr fun i=>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos (norm_pos_iff.mpr (nz i))))
  filter_upwards [small,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he ep
  have below (i:Fin m):∀ᶠ x in 𝓝 t,2*e<‖g i x‖:=
    continuousAt_const.eventually_lt (cont i).norm (by linarith [he i])
  filter_upwards [eventually_all.mpr below] with x hx
  apply Finset.prod_eq_one
  intro i _
  change ((radialCut e (g i x):ℝ):ℂ)=1
  rw [radialCut_high ep _ (hx i).le,Complex.ofReal_one]

theorem coordinate_error_vanishes (P:Matrix (Fin (d+1)) (Fin n) ℂ) (C:Rows n (d+1))
    (u:Fin n→Vec (d+1)→ℂ) (au:∀i,AnalyticAt ℂ (u i) 0) (nu:∀i,u i 0≠0)
    (zero:∀ᶠ z in 𝓝 (0:Vec (d+1)),∀j,z j=0→(∀k,k≠j→z k≠0)→normedVolume P C u z=0)
    (D:Rows m (d+1)) (a:Fin m→Vec (d+1)→ℂ) (aa:∀i,AnalyticAt ℂ (a i) 0) (na:∀i,a i 0≠0)
    (j:Fin (d+1)):
    ∃U∈𝓝 (0:Vec (d+1)), IsOpen U ∧ ∀S⊆U,MeasurableSet S→
      (∀ᶠ e:ℝ in 𝓝[>] 0,IntegrableOn (fun t=>dZ (markCut e D a) t (axis j)*cofactorFlux P (chartMonomial C u) axis j t) S) ∧
      Tendsto (fun e:ℝ=>∫t in S,‖dZ (markCut e D a) t (axis j)*
        cofactorFlux P (chartMonomial C u) axis j t‖) (𝓝[>] 0) (𝓝 0):=by
  classical
  obtain ⟨A,pa,cut⟩:=normal_cut_bound D a aa na j
  obtain ⟨B,pb,flux⟩:=cofactorFlux_corner_bound P C u au nu zero j
  let U0:=(unitPoly (d+1)) ∩ {x | (∀i,AnalyticAt ℂ (u i) x ∧ u i x≠0) ∧
    (∀i,AnalyticAt ℂ (a i) x ∧ a i x≠0) ∧
    (Torus x→∀e:ℝ,0<e→‖x j‖*‖dZ (markCut e D a) x (axis j)‖≤A) ∧
    (Torus x→(∏k,‖x (j.succAbove k)‖)*‖cofactorFlux P (chartMonomial C u) axis j x‖≤B*logProduct x)}
  have uu:U0∈𝓝 0:=inter_mem ((unitPoly_open _).mem_nhds (fun i _=>by simp))
    ((eventually_all.mpr fun i=>(au i).eventually_analyticAt.and ((au i).continuousAt.tendsto.eventually_ne (nu i))).and
      ((eventually_all.mpr fun i=>(aa i).eventually_analyticAt.and ((aa i).continuousAt.tendsto.eventually_ne (na i))).and (cut.and flux)))
  obtain ⟨Ucut,sub0,op,center⟩:=_root_.mem_nhds_iff.mp uu
  refine ⟨Ucut,op.mem_nhds center,op,?_⟩
  intro U su ms
  have sub:U⊆U0:=su.trans sub0
  let T:={x:Vec (d+1)|Torus x}
  let g:=chartMonomial D a
  let h:=chartMonomial C u
  let E (e:ℝ) (t:Vec (d+1)):=dZ (markCut e D a) t (axis j)*cofactorFlux P h axis j t
  have ae:∀ᵐ x ∂volume.restrict U,x∈U ∩ T:=((ae_restrict_mem ms).and
    (ae_restrict_of_ae (ae_torus (d+1))))
  have clean {x:Vec (d+1)} (xt:x∈U ∩ T):(∀i,AnalyticAt ℂ (g i) x ∧ g i x≠0) ∧
      (∀i,AnalyticAt ℂ (h i) x ∧ h i x≠0):=by
    have q:=sub xt.1
    exact ⟨fun i=>⟨chartMonomial_analytic D a x xt.2 (fun k=>(q.2.2.1 k).1) i,
      mul_ne_zero (q.2.2.1 i).2 (mon_torus D xt.2 i)⟩,
      fun i=>⟨chartMonomial_analytic C u x xt.2 (fun k=>(q.2.1 k).1) i,
      mul_ne_zero (q.2.1 i).2 (mon_torus C xt.2 i)⟩⟩
  have cont (e:ℝ):ContinuousOn (E e) (U∩T):=by
    intro x hx
    obtain ⟨cg,ch⟩:=clean hx
    have cm:ContDiffAt ℝ 1 (markCut e D a) x:=(wholeCut_c1 e).contDiffAt.comp x
      (contDiffAt_pi.mpr fun i=>((cg i).1.contDiffAt (n:=1)).restrict_scalars ℝ)
    have dc:=cm.continuousAt_fderiv (by simp)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul _ (analytic_cofactor_flux P h axis j x (fun i=>(ch i).1) (fun i=>(ch i).2)).continuousAt
    exact ((dc.clm_apply continuousAt_const).sub (continuousAt_const.mul (dc.clm_apply continuousAt_const))).div_const _
  have eqm:volume.restrict (U∩T)=volume.restrict U:=Measure.restrict_congr_set (by
    filter_upwards [ae_torus (d+1)] with x hx;exact propext (and_iff_left hx))
  have meas (e:ℝ):AEStronglyMeasurable (fun t=>‖E e t‖) (volume.restrict U):=by
    rw [←eqm];exact (cont e).norm.aestronglyMeasurable (ms.inter (torus_isOpen _).measurableSet)
  have L:Integrable (fun t=>A*B*crossingMajorant t) (volume.restrict U):=by
    have orig:=crossingMajorant_integrable (d+1)
    rw [tangential_restrict] at orig
    exact (orig.const_mul _).mono_measure (Measure.restrict_mono (fun x hx=>(sub hx).1) le_rfl)
  have bound:∀ᶠ e:ℝ in 𝓝[>] 0,∀ᵐ t ∂volume.restrict U,‖‖E e t‖‖≤A*B*crossingMajorant t:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e ep
    filter_upwards [ae] with t ht
    have q:=sub ht.1
    have hz:=q.2.2.2.1 ht.2 e ep
    have hf:=q.2.2.2.2 ht.2
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_mul,crossingMajorant_eq,←mul_div_assoc,
      le_div_iff₀ (Finset.prod_pos (fun i _=>norm_pos_iff.mpr (ht.2 i))), j.prod_univ_succAbove]
    change ‖dZ (markCut e D a) t (axis j)‖ * ‖cofactorFlux P h axis j t‖ * _ ≤ _
    calc
      _=(‖t j‖*‖dZ (markCut e D a) t (axis j)‖)*((∏k,‖t (j.succAbove k)‖)*‖cofactorFlux P h axis j t‖):=by ring
      _ ≤ A*(B*logProduct t):=mul_le_mul hz hf (by positivity) pa
      _ = _:=by ring
  have point:∀ᵐ t ∂volume.restrict U,Tendsto (fun e:ℝ=>‖E e t‖) (𝓝[>] 0) (𝓝 (0:ℝ)):=by
    filter_upwards [ae] with t ht
    have cg:=(clean ht).1
    apply tendsto_const_nhds.congr'
    filter_upwards [mark_eventually_flat g t (fun i=>(cg i).2) (fun i=>(cg i).1.continuousAt)] with e he
    have z:fderiv ℝ (markCut e D a) t=0:=he.fderiv_eq.trans (hasFDerivAt_const ..).fderiv
    simp [E,dZ,z]
  refine ⟨bound.mono (fun e he=>L.mono' (by rw [←eqm];exact (cont e).aestronglyMeasurable (ms.inter (torus_isOpen _).measurableSet)) (by simpa [E] using he)),?_⟩
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict U) (fun t=>A*B*crossingMajorant t) (Eventually.of_forall meas) bound L point
end EAC.ResultI.StrictCone.Trace16
end
