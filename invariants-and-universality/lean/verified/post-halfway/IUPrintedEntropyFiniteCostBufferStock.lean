module
public import IUPrintedEntropyRareApproximationStock
public import IUPrintedEntropyRatioBudgetStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set (EntropyAllowed X)}

theorem entropyGeometricWeight_toReal (n : ℕ) :
    (entropyGeometricWeight n).toReal = ((2:ℝ)⁻¹) ^ (n+1) := by
  simp only [entropyGeometricWeight,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat]

theorem entropy_finite_cost_buffer {a : X→ℝ} (haM : Measurable a)
    (ha : ∀ x,0<a x ∧ a x≤1) (haF : functionEntropy π a≠∞)
    (F : ℕ→FiniteEntropyBank I)
    (hlim : ∀ᵐ x ∂π, Tendsto (fun n=>(F n).cover x) atTop (𝓝 (a x)))
    (hrare : ∀ n,π {x | (F n).cover x<a x/2}≤entropyGeometricWeight n) :
    ∃ D : CountableEntropyBank I, functionEntropy π D.cover≠∞ := by
  choose B hB using fun n=>CountableEntropyBank.ofFinite (F n)
  obtain ⟨D,hD⟩ := CountableEntropyBank.fromMixture B entropyGeometricWeight entropyGeometricWeight_sum
  let bad (n : ℕ) : Set X := {x | (F n).cover x<a x/2}
  let T (x : X) := ∑' n, (bad n).indicator (fun _=>(1:ℝ≥0∞)) x
  have hm n : MeasurableSet (bad n) := measurableSet_lt (F n).cover_measurable (haM.div_const _)
  have hTm : Measurable T := Measurable.tsum (fun n=>measurable_const.indicator (hm n))
  have hTI : ∫⁻ x, T x ∂π ≤ 1 := by
    unfold T
    rw [lintegral_tsum (fun n=>(measurable_const.indicator (hm n)).aemeasurable)]
    refine (ENNReal.tsum_le_tsum (fun n=>?_)).trans_eq entropyGeometricWeight_sum
    exact (lintegral_indicator_one (hm n)).trans_le (hrare n)
  have hPt : ∀ᵐ x ∂π, extendedLogLoss (D.cover x) ≤
      extendedLogLoss (a x)+ENNReal.ofReal (Real.log 2)*(2+T x) := by
    filter_upwards [hlim] with x hx
    obtain ⟨j,hj⟩ := (hx.eventually (lt_mem_nhds (by linarith [(ha x).1] : a x/2<a x))).exists
    let h : ∃ j, a x/2≤(F j).cover x := ⟨j,hj.le⟩
    let l := Nat.find h
    have hgood : a x/2≤(F l).cover x := Nat.find_spec h
    have hEach (j : ℕ) (hj : j<l) : x∈bad j := lt_of_not_ge (Nat.find_min h hj)
    have hT : (l:ℝ≥0∞)≤T x := by
      have hs := ENNReal.sum_le_tsum (f:=fun j=>(bad j).indicator (fun _=>(1:ℝ≥0∞)) x)
        (Finset.range l)
      rw [Finset.sum_congr rfl (fun j hj=>indicator_of_mem (hEach j (Finset.mem_range.mp hj)) _),
        Finset.sum_const,Finset.card_range,nsmul_one] at hs
      exact hs
    have hd := (ENNReal.le_tsum (f:=fun i=>entropyGeometricWeight i*(B i).coverENN x) l).trans_eq (hD x).symm
    have hd' := ENNReal.toReal_mono ((D.coverENN_le x).trans_lt ENNReal.one_lt_top).ne hd
    have hFloor : ((2:ℝ)⁻¹) ^ (l+1)*(a x/2)≤D.cover x := by
      rw [ENNReal.toReal_mul,entropyGeometricWeight_toReal] at hd'
      exact (mul_le_mul_of_nonneg_left (hgood.trans_eq (hB l x).symm) (by positivity)).trans hd'
    have ha0 := (ha x).1
    have hlo : 0<((2:ℝ)⁻¹) ^ (l+1)*(a x/2) := by positivity
    have hlog := neg_le_neg (Real.log_le_log hlo hFloor)
    rw [Real.log_mul (by positivity : ((2:ℝ)⁻¹) ^ (l+1)≠0) (by positivity : a x/2≠0),
      Real.log_pow,Real.log_inv,Real.log_div (ha x).1.ne' (by norm_num : (2:ℝ)≠0),Nat.cast_add_one] at hlog
    have hlog' : -Real.log (D.cover x) ≤ -Real.log (a x)+Real.log 2*(2+(l:ℝ)) := by
      nlinarith
    rw [extendedLogLoss,ite_eq_left (hlo.trans_le hFloor),extendedLogLoss,ite_eq_left (ha x).1]
    refine (ENNReal.ofReal_le_ofReal hlog').trans ?_
    have hlog0 : 0≤-Real.log (a x) := neg_nonneg.mpr (Real.log_nonpos (ha x).1.le (ha x).2)
    have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    rw [ENNReal.ofReal_add hlog0 (by positivity),ENNReal.ofReal_mul hlog2,
      ENNReal.ofReal_add (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    gcongr
  have hLm := extendedLogLoss_measurable.comp haM
  have hf : (∫⁻ x,extendedLogLoss (a x)+ENNReal.ofReal (Real.log 2)*(2+T x) ∂π)≠∞ := by
    change (∫⁻ x,(extendedLogLoss ∘ a) x+ENNReal.ofReal (Real.log 2)*(2+T x) ∂π)≠∞
    let u (x : X) := (2:ℝ≥0∞)+T x
    have huM : Measurable u := measurable_const.add hTm
    have huI : ∫⁻ x, u x ∂π = 2+∫⁻ x, T x ∂π := by
      have h := lintegral_add_left (μ:=π) (f:=fun _ : X=>(2:ℝ≥0∞)) measurable_const T
      simpa only [u,lintegral_const,measure_univ,mul_one] using h
    rw [lintegral_add_left hLm]
    change functionEntropy π a + (∫⁻ x, ENNReal.ofReal (Real.log 2)*u x ∂π) ≠ ∞
    rw [lintegral_const_mul _ huM,huI]
    exact ENNReal.add_ne_top.mpr ⟨haF,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top,(hTI.trans_lt ENNReal.one_lt_top).ne⟩)⟩
  exact ⟨D,((lintegral_mono_ae hPt).trans_lt (lt_top_iff_ne_top.mpr hf)).ne⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropy_finite_cost_buffer
