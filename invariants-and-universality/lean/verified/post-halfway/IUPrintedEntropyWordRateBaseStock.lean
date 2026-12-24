module
public import IUPrintedEntropyVariationalExactStock
public import IUPrintedEntropyExponentialLowerStock
public import IUPrintedEntropyExponentialUpperStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable (I : Set (EntropyAllowed X)) (η : ℝ)

def WordCoverFeasible (n k : ℕ) : Prop :=
  ∃ J : Fin k→Fin n→EntropyAllowed X,
    (∀ i j,J i j∈I) ∧ ENNReal.ofReal (1-η)≤(fixedWordMeasure π n)
      (⋃ i,coordinateWordBox (fun j=>(J i j).val))

def wordCoverNumber (n : ℕ) : WithTop ℕ :=
  if h : ∃ k,WordCoverFeasible π I η n k then (Nat.find h : WithTop ℕ) else ⊤

def wordCoverRate (n : ℕ) : ℝ≥0∞ :=
  if h : ∃ k,WordCoverFeasible π I η n k then
    ENNReal.ofReal (Real.log (Nat.find h:ℝ)/(n:ℝ)) else ∞

omit [IsProbabilityMeasure π] in
theorem wordCoverNumber_exact (n : ℕ) :
    ((wordCoverNumber π I η n = ⊤) ↔ ¬∃ k,WordCoverFeasible π I η n k) ∧
    ∀ k : ℕ, wordCoverNumber π I η n = k ↔ IsLeast {k | WordCoverFeasible π I η n k} k := by
  by_cases h : ∃ k,WordCoverFeasible π I η n k
  · rw [wordCoverNumber,dite_eq_left h]
    refine ⟨by simp [h],?_⟩
    intro k
    change (Nat.find h : ℕ∞) = (k:ℕ∞) ↔ IsLeast {k | WordCoverFeasible π I η n k} k
    rw [ENat.natCast_inj]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h,fun j hj=>Nat.find_min' h hj⟩
    · intro hj
      exact le_antisymm (Nat.find_min' h hj.1) (hj.2 (Nat.find_spec h))
  · rw [wordCoverNumber,dite_eq_right h]
    have hn (k : ℕ) : ¬ IsLeast {k | WordCoverFeasible π I η n k} k := by
      intro hk
      exact h ⟨k,hk.1⟩
    exact ⟨by simp [h],fun k=> by simp [hn]⟩

omit [IsProbabilityMeasure π] in
theorem feasible_pos_of_hη (hη : η<1) {n k : ℕ}
    (h : WordCoverFeasible π I η n k) : 0<k := by
  by_contra! hk
  have h0 : k=0 := Nat.eq_zero_of_le_zero hk
  subst k
  obtain ⟨J,_,hC⟩ := h
  have e : (⋃ i : Fin 0,coordinateWordBox (fun j=>(J i j).val))=∅ := by
    ext x
    simp
  rw [e,measure_empty] at hC
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hη)).not_ge hC

omit [IsProbabilityMeasure π] in
theorem wordCoverRate_le_of_feasible (hη : η<1) {n k : ℕ} (hk : WordCoverFeasible π I η n k) :
    wordCoverRate π I η n ≤ ENNReal.ofReal (Real.log (k:ℝ)/(n:ℝ)) := by
  let h : ∃ k,WordCoverFeasible π I η n k := ⟨k,hk⟩
  rw [wordCoverRate,dite_eq_left h]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (Nat.cast_pos.mpr (feasible_pos_of_hη π I η hη (Nat.find_spec h)))
    (Nat.cast_le.mpr (Nat.find_min' h hk))) (Nat.cast_nonneg n)

theorem bounded_certificate_le_rate_liminf (hη : η<1) {b : X→ℝ}
    (hb : IsReciprocalCertificate π I b) (hi : Integrable (fun x=> -Real.log (b x)) π) :
    functionEntropy π b ≤ liminf (wordCoverRate π I η) atTop := by
  let m := ∫ x, -Real.log (b x) ∂π
  let c := (1-η)/2
  have hc : 0<c := by unfold c; linarith
  have hΦ : functionEntropy π b=ENNReal.ofReal m := by
    unfold functionEntropy m
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x=>
      neg_nonneg.mpr (Real.log_nonpos (hb.2.1 x).1.le (hb.2.1 x).2)))]
    exact lintegral_congr (fun x=>by simp only [extendedLogLoss,ite_eq_left ((hb.2.1 x).1)])
  have hδ (δ : ℝ) (hδp : 0<δ) : ENNReal.ofReal (m-δ) ≤ liminf (wordCoverRate π I η) atTop := by
    have hCover := eventual_coverCard_ge_reciprocal π hb.1 (fun x=>(hb.2.1 x).1)
      (fun x=>(hb.2.1 x).2) hi (sub_pos.mpr hη) hδp
    have hE : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.log c/(n:ℝ)+(m-δ)) ≤ wordCoverRate π I η n := by
      filter_upwards [hCover,eventually_gt_atTop (0:ℕ)] with n hn hNp
      by_cases h : ∃ k, WordCoverFeasible π I η n k
      · rw [wordCoverRate,dite_eq_left h]
        obtain ⟨J,hJ,hM⟩ := Nat.find_spec h
        have hC := hn (Nat.find h) (fun i j=>(J i j).val)
          (fun i j =>hb.2.2 (J i j) (hJ i j)) hM
        have hpos : (0:ℝ)< c*Real.exp ((n:ℝ)*(m-δ)) := mul_pos hc (Real.exp_pos _)
        have hL := Real.log_le_log hpos hC
        rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hL
        have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hNp
        have hE' : Real.log c/(n:ℝ)+(m-δ)≤Real.log (Nat.find h:ℝ)/(n:ℝ) := by
          apply (le_div_iff₀ hn0).mpr
          calc
            _ = Real.log c+(n:ℝ)*(m-δ) := by field_simp
            _ ≤ _ := hL
        exact ENNReal.ofReal_le_ofReal hE'
      · rw [wordCoverRate,dite_eq_right h]
        exact le_top
    have ht : Tendsto (fun n : ℕ=>ENNReal.ofReal (Real.log c/(n:ℝ)+(m-δ))) atTop
        (𝓝 (ENNReal.ofReal (m-δ))) := by
      have h : Tendsto (fun n : ℕ=>Real.log c/(n:ℝ)+(m-δ)) atTop (𝓝 (m-δ)) := by
        simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add_const (m-δ)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [←ht.liminf_eq]
    exact liminf_le_liminf hE
  rw [hΦ]
  have ht : Tendsto (fun j=>ENNReal.ofReal (m-entropyEps j)) atTop (𝓝 (ENNReal.ofReal m)) := by
    have h : Tendsto (fun j=>m-entropyEps j) atTop (𝓝 m) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=m)).sub entropyEps_tendsto_zero
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact le_of_tendsto' ht (fun j=>hδ _ (entropyEps_pos j))

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.wordCoverNumber_exact
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.bounded_certificate_le_rate_liminf
