module
public import StrictTraceArea16
public import StrictPositiveAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MeasureTheory Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14
variable {d n:ℕ}
theorem radial_mono {e b:ℝ} (ep:0<e) (le:e≤b) (z:ℂ):radialCut b z≤radialCut e z:=by
  have bp:=ep.trans_le le
  apply Real.smoothTransition.monotone
  apply div_le_div_of_nonneg_right _ (by norm_num:0≤(3:ℝ))
  apply sub_le_sub_right
  rw [←Complex.sq_norm,←Complex.sq_norm,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),
    Real.norm_of_nonneg (inv_nonneg.mpr ep.le)]
  gcongr
theorem cutreal (L:BP d) (e:ℝ) (x:Vec d):(baseCut L e x).re=∏i,radialCut e (baseMarks L x i):=by
  change (∏i,((radialCut e (baseMarks L x i):ℝ):ℂ)).re=_
  rw [←Complex.ofReal_prod];rfl
theorem cutoff_contradiction (p:Polynomial (BP (d+1))) (mon:p.Monic) (deg:0<p.natDegree)
    (Z:Marking (d+1) n) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (L:BP (d+1))
    (reg:finiteReg p Z (unramified L)) {x:Vec (d+1)} (hx:x∈unramified L) (pos:0<traceMass p Z P x):
    ¬ Tendsto (fun e:ℝ=> ∫y,‖traceFlux (baseCut L e) p Z P y‖) (𝓝[>] 0) (𝓝 0):=by
  intro vanish
  let F:=traceMass p Z P
  let H (e:ℝ) (y:Vec (d+1)):=baseCut L e y*(F y:ℂ)
  have non (y:Vec (d+1)):0≤F y:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have eq (e:ℝ) (y:Vec (d+1)):(H e y).re=(baseCut L e y).re*F y:=by simp [H]
  have op:IsOpen (unramified L):=(isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun v=>(polynomial_analytic L v).continuousAt)) continuous_const).inter (torus_isOpen _)
  have localpos:∀ᶠ y in 𝓝 x,0<F y:=continuousAt_const.eventually_lt (traced_divergence p mon deg Z P _ op reg hx).1 pos
  obtain ⟨b,hit,bpos⟩:=((cut_eventually_one L hx).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have bs:=global_trace_stokes p mon deg Z P L reg bpos
  have plus:0<(∫y,H b y).re:=by
    apply Atlas15.integral_real_pos_of_local (x:=x) bs.1
    · exact .of_forall fun t=>eq b t ▸ mul_nonneg ((base_cut_test L bpos).2.2.2 t).1 (non t)
    · filter_upwards [hit,localpos] with t one h
      rw [eq,show baseCut L b t=1 from one,Complex.one_re,one_mul];exact h
  have low:∀ᶠ e:ℝ in 𝓝[>] 0,(∫t,H b t).re≤∫t,‖traceFlux (baseCut L e) p Z P t‖:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds bpos)] with e ep eb
    have es:=global_trace_stokes p mon deg Z P L reg ep
    calc
      _ ≤ (∫t,H e t).re:=by
        change RCLike.re (∫t,H b t) ≤ RCLike.re (∫t,H e t)
        rw [←integral_re bs.1,←integral_re es.1]
        apply integral_mono bs.1.re es.1.re
        intro y;change (H b y).re≤(H e y).re
        rw [eq,eq,cutreal,cutreal]
        apply mul_le_mul_of_nonneg_right _ (non y)
        exact Finset.prod_le_prod₀ (fun _ _=>(radialCut_bounds ..).1) (fun _ _=>radial_mono ep eb.le _)
      _ ≤ ‖∫t,H e t‖:=Complex.re_le_norm _
      _ = ‖∫t,traceFlux (baseCut L e) p Z P t‖:=by rw [show (∫t,H e t)=_ from es.2.2,norm_neg]
      _ ≤ _:=norm_integral_le_integral_norm _
  exact plus.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds vanish low)
end EAC.ResultI.StrictCone.Trace16
end
