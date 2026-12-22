module
public import StrictShellRealZero16
public import WeightedCurrentVersion16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {p n:ℕ}
theorem germ_dz_smooth (k:Fin p){f:Vec p→ℂ}{x:Vec p}(h:ContDiffAt ℝ ∞ f x):ContDiffAt ℝ ∞ (dz k f) x:=by
  rw [dz_wop];have dirc (w:Vec p):ContDiffAt ℝ ∞ (dir w f) x:=(h.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((dirc _).add (contDiffAt_const.mul (dirc _))).div_const _
theorem compact_jets {μ:Measure (Vec p)}{M:Fin p→Fin p→Vec p→ℂ}(li:∀i j,LocallyIntegrable (M i j) μ)
    {K:Set (Vec p)}(kc:IsCompact K)(s b:Vec p→ℝ)(sc:∀x∈K,ContDiffAt ℝ ∞ s x)(bc:∀x∈K,ContDiffAt ℝ ∞ b x):
    IntegrableOn (HermitianPair M s b) K μ ∧ IntegrableOn (shellLevi M s) K μ:=by
  have grad(f:Vec p→ℝ)(sm:∀x∈K,ContDiffAt ℝ ∞ f x)(i:Fin p):ContinuousOn (fun x=>gradient f x i) K:=fun x hx=>(germ_dz_smooth i (Complex.ofRealCLM.contDiff.contDiffAt.comp x (sm x hx))).continuousAt.continuousWithinAt
  have levi(i j:Fin p):ContinuousOn (leviCoeff i j (lift s)) K:=fun x hx=>(germ_dz_smooth i (star_gradient_at j s (sc x hx))).continuousAt.continuousWithinAt
  constructor
  · change Integrable (fun x=>(∑i,∑j,(gradient s x i*conj (gradient b x j))*M i j x).re) (μ.restrict K)
    apply Integrable.re (𝕜:=ℂ);apply integrable_finsetSum;intro i _;apply integrable_finsetSum;intro j _
    exact IntegrableOn.continuousOn_mul ((grad s sc i).mul (Complex.continuous_conj.comp_continuousOn (grad b bc j))) ((li i j).integrableOn_isCompact kc) kc
  · apply Integrable.re (𝕜:=ℂ);apply integrable_finsetSum;intro i _;apply integrable_finsetSum;intro j _
    exact IntegrableOn.continuousOn_mul (levi i j) ((li i j).integrableOn_isCompact kc) kc
theorem pair_meas_ae {μ:Measure (Vec p)}(M:Fin p→Fin p→Vec p→ℂ)(me:∀i j,AEMeasurable (M i j) μ)(f g:Vec p→ℝ):
    AEMeasurable (HermitianPair M f g) μ:=by
  apply Complex.continuous_re.measurable.comp_aemeasurable
  unfold rowForm;apply Finset.aemeasurable_fun_sum;intro i _;apply Finset.aemeasurable_fun_sum;intro j _
  exact (((measurable_dz16 i (lift f)).mul (Complex.continuous_conj.measurable.comp (measurable_dz16 j (lift g)))).aemeasurable.mul (me i j))
theorem mixed_compact {μ:Measure (Vec p)}(M:Fin p→Fin p→Vec p→ℂ)
    (pos:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v))(me:∀i j,AEMeasurable (M i j) μ)
    (f g:Vec p→ℝ){K:Set (Vec p)}(fi:IntegrableOn (HermitianPair M f f) K μ)(gi:IntegrableOn (HermitianPair M g g) K μ):
    IntegrableOn (HermitianPair M f g) K μ:=by
  apply (fi.add gi).mono' ((pair_meas_ae M me f g).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_of_ae (s:=K) pos] with x hx
  let N:=fun i j=>M i j x;let a:=gradient f x;let b:=gradient g x
  have bd:=row_gram N hx a b
  have cc:=Complex.abs_re_le_norm (rowForm N a b)
  have pa:0≤(rowForm N a a).re:=(hx a).2
  have pb:0≤(rowForm N b b).re:=(hx b).2
  change |(rowForm N a b).re|≤(rowForm N a a).re+(rowForm N b b).re
  exact cc.trans (by nlinarith [sq_abs ((rowForm N a a).re-(rowForm N b b).re),sq_nonneg ((rowForm N a a).re-(rowForm N b b).re),norm_nonneg (rowForm N a b),sq_nonneg (‖rowForm N a b‖-((rowForm N a a).re+(rowForm N b b).re))])
/-- Local integrability on all compact collars around the spatial shell,
without assuming the logarithmic time differential is bounded there. -/
theorem six_compact {μ:Measure (Vec p)}{M:Fin p→Fin p→Vec p→ℂ}
    (li:∀i j,LocallyIntegrable (M i j) μ)(pos:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v))
    (s b l:Vec p→ℝ)(fi:LocallyIntegrable (HermitianPair M l l) μ){K:Set (Vec p)}(kc:IsCompact K)
    (sc:∀x∈K,ContDiffAt ℝ ∞ s x)(bc:∀x∈K,ContDiffAt ℝ ∞ b x):
    IntegrableOn (HermitianPair M s s) K μ ∧ IntegrableOn (HermitianPair M l s) K μ ∧
    IntegrableOn (HermitianPair M l l) K μ ∧ IntegrableOn (shellLevi M s) K μ ∧
    IntegrableOn (HermitianPair M b s) K μ ∧ IntegrableOn (HermitianPair M b l) K μ:=by
  have eg:=compact_jets li kc s s sc sc;have bb:=compact_jets li kc b b bc bc;have ff:=fi.integrableOn_isCompact kc
  have me i j:=(li i j).aestronglyMeasurable.aemeasurable
  exact ⟨eg.1,mixed_compact M pos me l s ff eg.1,ff,eg.2,(compact_jets li kc b s bc sc).1,mixed_compact M pos me b l bb.1 ff⟩
end EAC.ResultI.Weighted15.Shell16
end
