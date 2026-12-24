module
public import IUPrintedEntropyWordRateBaseStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set (EntropyAllowed X)} {η : ℝ}

theorem rate_limsup_le_countable_cost (hη : 0<η) (hη1 : η<1) (B : CountableEntropyBank I) :
    limsup (wordCoverRate π I η) atTop≤functionEntropy π B.cover := by
  by_cases hf : functionEntropy π B.cover=∞
  · rw [hf]
    exact le_top
  have hp := functionEntropy_pos_ae π B.cover_measurable hf
  have hi := negLog_integrable_of_finite_entropy π B.cover_measurable
    (Eventually.of_forall fun x=>(B.cover_bounds x).2) hf
  let m := ∫ x, -Real.log (B.cover x) ∂π
  have hlog0 (x : X) : 0≤-Real.log (B.cover x) :=
    neg_nonneg.mpr (Real.log_nonpos (B.cover_bounds x).1 (B.cover_bounds x).2)
  have hm0 : 0≤m := integral_nonneg hlog0
  have hΦ : functionEntropy π B.cover=ENNReal.ofReal m := by
    unfold functionEntropy m
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hlog0)]
    exact lintegral_congr_ae (hp.mono fun x hx=>by simp only [extendedLogLoss,ite_eq_left hx])
  have hPos : ∀ᵐ x ∂π, 0<B.coverENN x := hp.mono fun x hx=>by
    have ht : 0<(B.coverENN x).toReal := hx
    exact (ENNReal.toReal_pos_iff.mp ht).1
  have hMix (δ : ℝ) (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop, WordCoverFeasible π I η n (printedSamplingBudget n m δ) := by
    have hC := eventual_samplingCover_of_countableMixture π B.weight B.weight_sum
      (fun i=>(B.sets i).val) (fun i=>(B.sets i).property) hPos hi hη hη1.le hδ
    change ∀ᶠ n : ℕ in atTop, ∃ J : Fin (printedSamplingBudget n m δ)→Fin n→ℕ,
      1-ENNReal.ofReal η ≤ (fixedWordMeasure π n) (sampledBankCover (fun i=>(B.sets i).val) J) at hC
    filter_upwards [hC] with n hn
    obtain ⟨J,hJ⟩ := hn
    refine ⟨fun i j=>B.sets (J i j),fun i j=>B.allowed _,?_⟩
    have he : ENNReal.ofReal (1-η)=1-ENNReal.ofReal η := by
      rw [ENNReal.ofReal_sub 1 hη.le,ENNReal.ofReal_one]
    rw [he]
    exact hJ
  have hδ (δ : ℝ) (hδp : 0<δ) :
      limsup (wordCoverRate π I η) atTop≤ENNReal.ofReal (m+2*δ) := by
    have hE : ∀ᶠ n : ℕ in atTop, wordCoverRate π I η n ≤ ENNReal.ofReal (Real.log 2/(n:ℝ)+(m+2*δ)) := by
      filter_upwards [hMix δ hδp,eventually_gt_atTop (0:ℕ)] with n hK hn
      refine (wordCoverRate_le_of_feasible π I η hη1 hK).trans ?_
      let q := (n:ℝ)*(m+2*δ)
      have hq : 0≤q := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hExp := Real.one_le_exp_iff.mpr hq
      have hk : (printedSamplingBudget n m δ:ℝ) ≤ 2*Real.exp q := by
        have h := Nat.ceil_lt_add_one (Real.exp_pos q).le
        exact h.le.trans (by linarith)
      have hpK : (0:ℝ)<printedSamplingBudget n m δ :=
        Nat.cast_pos.mpr (feasible_pos_of_hη π I η hη1 hK)
      have hLog := Real.log_le_log hpK hk
      rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at hLog
      apply ENNReal.ofReal_le_ofReal
      have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
      apply (div_le_iff₀ hnR).mpr
      calc
        _ ≤ Real.log 2+q := hLog
        _ = _ := by dsimp [q]; field_simp
    have ht : Tendsto (fun n : ℕ=>ENNReal.ofReal (Real.log 2/(n:ℝ)+(m+2*δ))) atTop
        (𝓝 (ENNReal.ofReal (m+2*δ))) := by
      have h : Tendsto (fun n : ℕ=>Real.log 2/(n:ℝ)+(m+2*δ)) atTop (𝓝 (m+2*δ)) := by
        simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add_const (m+2*δ)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [←ht.limsup_eq]
    exact limsup_le_limsup hE
  rw [hΦ]
  have ht : Tendsto (fun j=>ENNReal.ofReal (m+2*entropyEps j)) atTop (𝓝 (ENNReal.ofReal m)) := by
    have h : Tendsto (fun j=>m+2*entropyEps j) atTop (𝓝 m) := by
      simpa only [mul_zero,add_zero] using (entropyEps_tendsto_zero.const_mul (2:ℝ)).const_add m
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact ge_of_tendsto' ht (fun j=>hδ _ (entropyEps_pos j))

theorem rate_limsup_le_countableInf (hη : 0<η) (hη1 : η<1) :
    limsup (wordCoverRate π I η) atTop≤countableEntropyInf π I :=
  le_iInf (rate_limsup_le_countable_cost π hη hη1)

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.rate_limsup_le_countableInf
