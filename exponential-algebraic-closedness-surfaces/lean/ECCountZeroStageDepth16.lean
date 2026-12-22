module
public import ECCountZeroStageFloor16
public import StrictPhysicalResidualTest16
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15 EACJensen16.OldGrowth
variable {n:ℕ}{V:Set (Point n)}
theorem log_depth_le_power (m:ℕ){t:ℂ}(nt:t≠0):
    exp (-(m:ℝ)*(1+log ‖t‖⁻¹))≤‖t‖^m:=by
  rw [log_inv,show -(m:ℝ)*(1 + -log ‖t‖)=-(m:ℝ)+(m:ℝ)*log ‖t‖ by ring,exp_add,exp_nat_mul,exp_log (norm_pos_iff.mpr nt)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m)))
theorem small_sets {α ι:Type*}[MeasurableSpace α]{μ:Measure α}{l:Filter ι}[l.IsCountablyGenerated]
    {K:Set α}(box:MeasurableSet K)(fin:μ K≠⊤){E:ι→Set α}(meas:∀ᶠi in l,MeasurableSet (E i))
    (sub:∀i,E i⊆K)(gone:∀ᵐx ∂μ,∀ᶠi in l,x∉E i):Tendsto (fun i=>μ (E i)) l (𝓝 0):=by
  let one:=fun _:α=>(1:ℝ≥0∞)
  have bd(i)(x): (E i).indicator one x≤K.indicator one x:=by
    by_cases hx:x∈E i
    · simp only [indicator_of_mem hx,indicator_of_mem (sub i hx),le_refl]
    · rw [indicator_of_notMem hx];exact bot_le
  have conv:=tendsto_lintegral_filter_of_dominated_convergence (μ:=μ) (l:=l) (F:=fun i=>(E i).indicator one)
    (f:=fun _=>0) (K.indicator one) (meas.mono (fun _ h=>measurable_const.indicator h))
    (Eventually.of_forall (fun i=>ae_of_all _ (bd i)))
    (by have e : (∫⁻a, K.indicator one a ∂μ) = μ K := lintegral_indicator_one box
        rw [e]; exact fin)
    (gone.mono fun x h=>tendsto_const_nhds.congr' (h.mono fun i ni=>(indicator_of_notMem ni one).symm))
  simpa only [lintegral_zero] using conv.congr' (meas.mono fun i m=>lintegral_indicator_one m)
theorem zero_stage_depth (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (p:Polynomial (CoordRing (addClosure V)))(pn:p≠0):
    ∃U:Set (Vec 2),IsOpen U ∧ imagCenter v∈U ∧∃m:ℕ,∀K⊆U,IsCompact K→
      Tendsto (fun t:ℂ=>volume {x∈K | ‖clockRead (addClosure V) p t (restored w t x)‖≤exp (-(m:ℝ)*(1+log ‖t‖⁻¹))})
        (𝓝[≠] 0) (𝓝 0):=by
  obtain ⟨U,op,mem,m,f,nf,low⟩:=zero_stage_floor sf w base v vi p pn
  obtain ⟨r,rp,hol⟩:=physical_product_near (w.hol _ vi)
  refine ⟨U∩ball (imagCenter v) r,op.inter isOpen_ball,⟨mem,mem_ball_self rp⟩,m,?_⟩
  intro K sub cmp
  apply small_sets cmp.isClosed.measurableSet cmp.measure_lt_top.ne
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp),self_mem_nhdsWithin] with t ht nt
    let rd:=fun x:Vec 2=>clockRead (addClosure V) p t (restored w t x)
    have ct:ContinuousOn rd K:=by
      intro y hy
      have a:=read_analytic w (show t≠0 from nt) (hol t ht y (sub hy).2)
      have hh:AnalyticAt ℂ rd y:=by
        apply Finset.analyticAt_fun_sum
        intro i hi
        exact ((view_analytic _ _).comp a).fun_mul analyticAt_const
      exact hh.continuousAt.continuousWithinAt
    let L:=exp (-(m:ℝ)*(1+log ‖t‖⁻¹))
    exact (ct.norm.preimage_isClosed_of_isClosed cmp.isClosed (isClosed_Iic (a:=L))).measurableSet
  · exact fun _ x mem=>mem.1
  · have ae:∀ᵐx:Vec 2,MvPolynomial.eval x f≠0:=generic_polynomial_ae 2 (fun _=>volume) f nf
    filter_upwards [ae] with x nx
    by_cases hx:x∈K
    · filter_upwards [low x (sub hx).1 nx,self_mem_nhdsWithin] with t ht nt
      exact fun h=>(not_le_of_gt ((log_depth_le_power m nt).trans_lt ht)) h.2
    · exact Eventually.of_forall fun _ h=>hx h.1
end EAC.ResultI.Weighted15.Block16
end
