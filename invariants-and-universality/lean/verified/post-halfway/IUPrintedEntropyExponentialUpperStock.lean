module
public import IUPrintedEntropyExponentialLowerStock
public import IUPrintedEntropyRandomBankStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def countableLogScore (a : X→ℝ≥0∞) (x : X) : ℝ :=
  -Real.log (a x).toReal

omit [MeasurableSpace X] in
theorem wordCoverage_exp_neg_sum {a : X→ℝ≥0∞} {n : ℕ} (x : Fin n→X)
    (ha : ∀ i, a (x i) ≤ 1) (hp : ∀ i, 0<a (x i)) :
    wordWeight a x = ENNReal.ofReal (Real.exp (-wordSum (countableLogScore a) x)) := by
  have hneg : wordSum (fun y => -countableLogScore a y) x = -wordSum (countableLogScore a) x := by
    simp only [wordSum,Finset.sum_neg_distrib]
  rw [← hneg,← wordExpWeight_eq]
  unfold wordWeight
  apply Finset.prod_congr rfl
  intro i _
  have ht : a (x i) ≠ ∞ := (lt_of_le_of_lt (ha i) ENNReal.one_lt_top).ne
  have hh := ENNReal.toReal_pos (hp i).ne' ht
  change a (x i) = ENNReal.ofReal (Real.exp (-(-Real.log (a (x i)).toReal)))
  rw [neg_neg,Real.exp_log hh,ENNReal.ofReal_toReal ht]

theorem uncoveredPower_le_exp {a : ℝ≥0∞} (ha : a≤1) (k : ℕ) :
    (1-a)^k ≤ ENNReal.ofReal (Real.exp (-(k:ℝ)*a.toReal)) := by
  have ht : a ≠ ∞ := (lt_of_le_of_lt ha ENNReal.one_lt_top).ne
  have h₁ : (1:ℝ≥0∞)-a ≤ ENNReal.ofReal (Real.exp (-a.toReal)) := by
    rw [← ENNReal.ofReal_toReal ht,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-a.toReal)])
  have hh := pow_le_pow_left' h₁ k
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul,
    show (k:ℝ)*(-a.toReal) = -(k:ℝ)*a.toReal by ring] at hh
  exact hh

def printedSamplingBudget (n : ℕ) (m δ : ℝ) : ℕ :=
  ⌈Real.exp ((n:ℝ)*(m+2*δ))⌉₊

/-- If the countable mixture has finite logarithmic cost and is positive
a.e., the printed exponential-size bank really covers the requested mass
on the original arbitrary measurable probability space. -/
theorem eventual_samplingCover_of_countableMixture (p : ℕ→ℝ≥0∞) (hp : ∑' j,p j=1)
    (J : ℕ→Set X) (hJ : ∀ j,MeasurableSet (J j))
    (hPos : ∀ᵐ x ∂π, 0 < countableMixtureCoverage p J x)
    (hInt : Integrable (countableLogScore (countableMixtureCoverage p J)) π)
    {η δ : ℝ} (hη : 0<η) (hη1 : η≤1) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∃ B :
      Fin (printedSamplingBudget n (∫ a, countableLogScore (countableMixtureCoverage p J) a ∂π) δ)→Fin n→ℕ,
      1-ENNReal.ofReal η ≤ (fixedWordMeasure π n) (sampledBankCover J B) := by
  let _ := mixtureIndexLaw_prob p hp
  let a := countableMixtureCoverage p J
  let f := countableLogScore a
  let m := ∫ x, f x ∂π
  have ha1 (x : X) : a x ≤ 1 := by
    rw [show a x = mixtureIndexLaw p {i | x∈J i} by exact (countableMixtureCoverage_read p J x).symm]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hf : Measurable f :=
    (Real.measurable_log.comp (countableMixtureCoverage_measurable p J hJ).ennreal_toReal).neg
  have hf₀ (x : X) : 0≤f x := neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.one_ne_top (ha1 x)).trans_eq ENNReal.toReal_one))
  have hExp : ∀ᶠ n : ℕ in atTop, Real.exp (-((n:ℝ)*δ)) < η/2 := by
    have hn' : Tendsto (fun n : ℕ => δ * (n:ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    have hn'' : Tendsto (fun n : ℕ => (n:ℝ)*δ) atTop atTop := by
      simpa only [mul_comm δ] using hn'
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hn'').eventually (gt_mem_nhds (by positivity))
  filter_upwards [wordMean_bad_event_of_integrable_nonneg π hf hInt hf₀ hδ
    (by positivity : 0<(η/2)),hExp,eventually_gt_atTop (0:ℕ)] with n hBad hdec hn
  let ν := fixedWordMeasure π n
  let k := printedSamplingBudget n m δ
  let T : Set (Fin n→X) := {x | δ ≤ |wordMean f x-m|}
  let α : (Fin n→X) → ℝ≥0∞ := wordWeight a
  let q : (Fin n→X) → ℝ≥0∞ := fun x => (1-α x)^k
  have hTm : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((wordMean_measurable hf).sub_const m))
  have hα1 (x : Fin n→X) : α x ≤ 1 := Finset.prod_le_one (fun i _ => ha1 (x i))
  have hq1 (x : Fin n→X) : q x ≤ 1 :=
    (pow_le_pow_left' (tsub_le_self : 1-α x ≤ (1:ℝ≥0∞)) k).trans_eq (one_pow k) 
  have hPosWord : ∀ᵐ x ∂ν, ∀ i, 0<a (x i) := ae_all_iff.mpr fun i =>
    (fixedWordMeasure_eval_preserving π i).quasiMeasurePreserving.ae hPos
  have hGood : ∀ᵐ x ∂ν.restrict Tᶜ, q x ≤ ENNReal.ofReal (Real.exp (-((n:ℝ)*δ))) := by
    filter_upwards [ae_restrict_of_ae hPosWord,ae_restrict_mem hTm.compl] with x hx hxT
    have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hμ : wordMean f x < m+δ := by
      have h := (abs_lt.mp (lt_of_not_ge (show ¬δ ≤ |wordMean f x-m| from hxT))).2
      linarith
    have hS : wordSum f x ≤ (n:ℝ)*(m+δ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hnR).mp hμ.le
    have hA : Real.exp (-(n:ℝ)*(m+δ)) ≤ (α x).toReal := by
      change Real.exp (-(n:ℝ)*(m+δ)) ≤ (wordWeight a x).toReal
      rw [wordCoverage_exp_neg_sum x (fun i => ha1 _) hx,ENNReal.toReal_ofReal (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      linarith
    have hk : Real.exp ((n:ℝ)*(m+2*δ)) ≤ (k:ℝ) := Nat.le_ceil _
    have hkA : Real.exp ((n:ℝ)*δ) ≤ (k:ℝ)*(α x).toReal := by
      calc
        _ = Real.exp ((n:ℝ)*(m+2*δ))*Real.exp (-(n:ℝ)*(m+δ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul hk hA (Real.exp_pos _).le (Nat.cast_nonneg _)
    exact (uncoveredPower_le_exp (hα1 x) k).trans <| ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp ((n:ℝ)*δ)]))
  have h₁ : ∫⁻ x in T, q x ∂ν ≤ ν T :=
    (lintegral_mono hq1).trans_eq (by rw [lintegral_const,one_mul,Measure.restrict_apply_univ])
  have h₂ : ∫⁻ x in Tᶜ, q x ∂ν ≤ ENNReal.ofReal (Real.exp (-((n:ℝ)*δ))) := by
    refine (lintegral_mono_ae hGood).trans ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-((n:ℝ)*δ)))*1 :=
        mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans_eq measure_univ)
      _ = _ := mul_one _ 
  have he : ∫⁻ x, q x ∂ν < ENNReal.ofReal η := by
    rw [← lintegral_add_compl q hTm]
    calc
      _ ≤ ν T + ENNReal.ofReal (Real.exp (-((n:ℝ)*δ))) := add_le_add h₁ h₂
      _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) :=
        ENNReal.add_lt_add hBad ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdec)
      _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact exists_cover_of_expectedUncovered_lt π p hp J hJ n k (by simpa using ENNReal.ofReal_le_ofReal hη1) he

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.eventual_samplingCover_of_countableMixture
