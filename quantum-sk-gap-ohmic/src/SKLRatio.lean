module
public import SKLLocal

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

def lRatio (Z u v : ℝ) (ν : Measure ℝ) (m : ℝ) :=
  Z * Real.exp (-u*m-v*m^2/2) * mgf id ν m

variable {Z : ℝ}

theorem l_ratio_nonneg (h : 0 < Z) (u v : ℝ) (ν : Measure ℝ) (m : ℝ) :
    0 ≤ lRatio Z u v ν m :=
  mul_nonneg (mul_nonneg h.le (Real.exp_pos _).le) mgf_nonneg

theorem l_ratio_analytic (n : ν ≤ lBase v u C) (Z a b : ℝ) :
    AnalyticOnNhd ℝ (lRatio Z a b ν) univ := by
  intro m hm
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).sub
    (((analyticAt_const.mul (analyticAt_id.pow 2))).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0))).rexp').mul
    (l_analytic n m hm)

theorem l_ratio_continuous (n : ν ≤ lBase v u C) (Z a b : ℝ) :
    Continuous (lRatio Z a b ν) :=
  continuous_iff_continuousAt.mpr fun x => (l_ratio_analytic n Z a b x (mem_univ _)).continuousAt

theorem l_ratio_local (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) (Z : ℝ) (hw : Tendsto w F (𝓝 v)) :
    TendstoLocallyUniformly (fun k => lRatio Z u (w k) (P k)) (lRatio Z u v ν) F := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro m
  let G := F ×ˢ 𝓝 m
  have i : Tendsto (@Prod.snd ℕ ℝ) G (𝓝 m) := tendsto_snd
  have j : Tendsto (@Prod.fst ℕ ℝ) G F := tendsto_fst
  have e := (l_ratio_continuous n Z u v).tendsto m
  have b := (((i.const_mul (-u)).sub (((hw.comp j).mul (i.pow 2)).div_const 2)).rexp.const_mul Z).mul
    (l_real_joint p n t j i)
  exact ((e.comp i).prodMk_nhds b).mono_right (nhds_le_uniformity _)

theorem l_integrable [IsFiniteMeasure μ] (hμ : μ.support = Icc (-1) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M,r⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun x => ‖f x‖) (Icc (-1) 1) from hf.norm.continuousOn)
  apply Integrable.of_bound hf.aestronglyMeasurable M
  filter_upwards [μ.support_mem_ae] with x hx
  exact r ⟨x,hμ ▸ hx,rfl⟩

theorem l_ratio_set [IsProbabilityMeasure μ] (hμ : μ.support = Icc (-1) 1)
    (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) (Z : ℝ) (hw : Tendsto w F (𝓝 v)) (S : Set ℝ) :
    Tendsto (fun k => ∫ x in S, lRatio Z u (w k) (P k) x ∂μ) F
      (𝓝 (∫ x in S, lRatio Z u v ν x ∂μ)) := by
  have U := tendstoLocallyUniformly_iff_forall_isCompact.mp (l_ratio_local p n t Z hw)
    (Icc (-1) 1) isCompact_Icc
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp U (ε/2) (by positivity),p] with k hk pk
  rw [dist_comm,dist_eq_norm,← integral_sub
    (l_integrable hμ (l_ratio_continuous n Z u v)).integrableOn
    (l_integrable hμ (l_ratio_continuous pk Z u (w k))).integrableOn]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=ε/2) ?_) ?_
  · filter_upwards [ae_restrict_of_ae μ.support_mem_ae] with x hx
    rw [← dist_eq_norm]
    exact (hk x (hμ ▸ hx)).le
  · rw [Measure.real,Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (measureReal_le_one (μ:=μ) (s:=S)))
      (by linarith)

-- REPORTS
end SK
end
end
#check SK.l_ratio_nonneg
#print axioms SK.l_ratio_nonneg
#check SK.l_ratio_analytic
#print axioms SK.l_ratio_analytic
#check SK.l_ratio_continuous
#print axioms SK.l_ratio_continuous
#check SK.l_ratio_local
#print axioms SK.l_ratio_local
#check SK.l_integrable
#print axioms SK.l_integrable
#check SK.l_ratio_set
#print axioms SK.l_ratio_set
