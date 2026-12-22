module
public import StrictDenseAverages15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
variable {X:Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

theorem reach_every_interval (p:ℝ→X)
    (law:∀f:C(X,ℂ),Tendsto (dyadicMean (fun t=>f (p t))) atTop (𝓝 (haarFunctional μ f)))
    (target:X) (ε:ℝ) (ep:0<ε) :
    ∀ᶠ T:ℝ in atTop,∃R∈Icc T (2*T),dist (p R) target<ε := by
  let b (x:X):ℝ:=max (ε-dist x target) 0
  have cb:Continuous b:=by unfold b;fun_prop
  let f:C(X,ℂ):=⟨fun x=>(b x:ℂ),Complex.continuous_ofReal.comp cb⟩
  have realpos:0<∫x,b x ∂μ:=integral_pos_of_integrable_nonneg_nonzero cb
    (cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _=>le_max_right _ _) (x:=target) (by simp [b,ep.ne',ep.le])
  have nz:haarFunctional μ f≠0:=by
    change (∫x,(b x:ℂ) ∂μ)≠0
    rw [integral_complex_ofReal];exact Complex.ofReal_ne_zero.mpr realpos.ne'
  filter_upwards [(law f).eventually_ne nz,eventually_gt_atTop (0:ℝ)] with T yn tp
  by_contra! bad
  apply yn
  unfold dyadicMean
  have z:(∫x in T..2*T,f (p x))=0:=by
    calc _ = (∫_ : ℝ in T..2*T,(0:ℂ)):=by
           apply intervalIntegral.integral_congr;intro x hx
           have hx':x∈Icc T (2*T):=uIcc_of_le (show T≤2*T by linarith) ▸ hx
           have far:=bad x hx'
           change ((max (ε-dist (p x) target) 0:ℝ):ℂ)=0
           rw [max_eq_right (by linarith : ε-dist (p x) target≤0)]
           simp
         _ = _ :=by simp
  rw [z,mul_zero]

theorem choose_reaching {p:ℝ→X} {target:X}
    (hits:∀e:ℝ,0<e→∀ᶠ T:ℝ in atTop,∃R∈Icc T (2*T),dist (p R) target<e) :
    ∃R:ℕ→ℝ, Tendsto R atTop atTop ∧Tendsto (p∘R) atTop (𝓝 target) := by
  have pick (j:ℕ):∃R:ℝ,(j:ℝ)≤R ∧ dist (p R) target<1/((j:ℝ)+1):=by
    obtain ⟨T,⟨R,box,near⟩,gt⟩:=((hits (1/((j:ℝ)+1)) (by positivity)).and (eventually_ge_atTop (j:ℝ))).exists
    exact ⟨R,gt.trans box.1,near⟩
  choose R grow near using pick
  exact ⟨R,tendsto_atTop_mono grow tendsto_natCast_atTop_atTop,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- One full phase limit along the SAME scales as a prescribed quotient phase. -/
theorem lift_reaching {Z:Type*} [PseudoMetricSpace Z] [CompactSpace Z] (phase:ℝ→Z)
    (π:Z→X) (cπ:Continuous π) (target:X)
    (hits:∀e:ℝ,0<e→∀ᶠ T:ℝ in atTop,∃R∈Icc T (2*T),dist (π (phase R)) target<e) :
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Z,π θ=target ∧Tendsto (phase∘R) atTop (𝓝 θ) := by
  obtain ⟨R,rt,lim⟩:=choose_reaching (p:=π∘phase) hits
  obtain ⟨θ,_,b,mono,pl⟩:=isCompact_univ.tendsto_subseq (x:=phase∘R) (fun _=>Set.mem_univ _)
  exact ⟨R∘b,rt.comp mono.tendsto_atTop,θ,tendsto_nhds_unique (cπ.continuousAt.tendsto.comp pl) (lim.comp mono.tendsto_atTop),pl⟩
end EAC.ResultI.Phase15
end
