module
public import SKCommonVolume

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}

theorem common_pressure_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    |commonPressure n Γ β γ a X - correctedPressure n Γ β 1 X| ≤
      (n:ℝ)^(-(1/2-γ))*12 := by
  let W := fun g : Sample n => Real.log (volumeZ Γ β 1 (-(β^2/4)) X g)
  have i : Integrable (fun z : Combined n => W z.1) (combinedLaw n) :=
    (log_volume_int hg hb n 1 (-(β^2/4)) X).comp_fst _
  have m : Measurable (logShift (n:=n) Γ β γ a X) :=
    (common_volume_meas hg hb n γ a X).log.sub
      ((volume_meas hg hb n 1 (-(β^2/4)) X).log.comp measurable_fst)
  have b := log_shift_cost hg hb hn ha γ X
  have c := (price_average hn γ).1.comp_snd (disorder n)
  have r : Integrable (logShift Γ β γ a X) (combinedLaw n) :=
    c.mono' m.aestronglyMeasurable (by simpa only [Real.norm_eq_abs,combinedLaw] using b)
  have l : |∫ z, logShift Γ β γ a X z ∂combinedLaw n| ≤ (n:ℝ)^(γ+1/2)*12 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le c (by simpa only [Real.norm_eq_abs,combinedLaw] using b)).trans ?_
    rw [integral_fun_snd (seriesCap γ),probReal_univ,one_smul]
    exact (price_average hn γ).2
  have e : Integrable (fun z => Real.log (commonVolume Γ β γ a X z)) (combinedLaw n) := by
    simpa only [Pi.add_def,logShift,W,sub_add_cancel] using r.add i
  unfold logShift at l
  rw [integral_sub e i,combinedLaw,integral_fun_fst W,probReal_univ,one_smul] at l
  simp only [commonPressure,correctedPressure,quenched,samplePressure,one_pow,one_mul,integral_div,
    ← sub_div,abs_div,Nat.abs_cast]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
  refine l.trans_eq ?_
  rw [show γ+1/2 = -(1/2-γ)+1 by ring,Real.rpow_add (by positivity),Real.rpow_one]
  ring

theorem common_pressure_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) (X : Kern)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
      |commonPressure n Γ β γ a X - physicalF Γ β X| < ε := by
  have l := ((tendsto_rpow_neg_atTop (show 0 < 1/2-γ by linarith)).comp
    tendsto_natCast_atTop_atTop).mul_const 12
  rw [zero_mul] at l
  filter_upwards [eventually_gt_atTop 0,l.eventually (gt_mem_nhds (half_pos p)),
    (Metric.tendsto_nhds.mp (physicalF_exact hg hb X)) _ (half_pos p)] with n hn w v a r
  rw [Real.dist_eq] at v
  refine (abs_sub_le _ (correctedPressure n Γ β 1 X) _).trans_lt ?_
  exact (add_lt_add ((common_pressure_cost hg hb hn r γ X).trans_lt w) v).trans_eq (add_halves _)

-- REPORTS
end SK
end
end
#check SK.common_pressure_cost
#print axioms SK.common_pressure_cost
#check SK.common_pressure_limit
#print axioms SK.common_pressure_limit
