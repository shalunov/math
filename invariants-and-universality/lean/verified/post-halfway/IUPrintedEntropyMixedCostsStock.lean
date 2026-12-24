module
public import IUPrintedEntropyFiniteCostBufferStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

theorem functionEntropy_scale {a : X→ℝ} (h0 : ∀ᵐ x ∂π, 0<a x ∧ a x≤1)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    functionEntropy π (fun x=>t*a x) = functionEntropy π a+ENNReal.ofReal (-Real.log t) := by
  have hEq : ∀ᵐ x ∂π, extendedLogLoss (t*a x)=extendedLogLoss (a x)+ENNReal.ofReal (-Real.log t) := by
    filter_upwards [h0] with x hp
    simp only [extendedLogLoss,ite_eq_left (mul_pos ht hp.1),ite_eq_left hp.1,
      Real.log_mul ht.ne' hp.1.ne']
    rw [neg_add,add_comm,ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hp.1.le hp.2))
      (neg_nonneg.mpr (Real.log_nonpos ht.le ht1))]
  unfold functionEntropy
  rw [lintegral_congr_ae hEq,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]

def entropyMix {X : Type*} (t : ℝ) (a b : X→ℝ) (x : X) : ℝ := (1-t)*a x+t*b x

theorem functionEntropy_mix_aeLimit
    {a d : X→ℝ} {f : ℕ→X→ℝ}
    (hM : ∀ n, Measurable (f n)) (hdM : Measurable d)
    (h0 : ∀ n x,0≤f n x) (h1 : ∀ x,0≤a x)
    (hd1 : ∀ x,d x≤1) (hdF : functionEntropy π d≠∞)
    (hT : ∀ᵐ x ∂π, Tendsto (fun n=>f n x) atTop (𝓝 (a x))) {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    Tendsto (fun n=>functionEntropy π (entropyMix t (f n) d)) atTop
      (𝓝 (functionEntropy π (entropyMix t a d))) := by
  have hp := functionEntropy_pos_ae π hdM hdF
  unfold functionEntropy
  apply tendsto_lintegral_of_dominated_convergence (fun x=>extendedLogLoss (t*d x))
  · exact fun n=>extendedLogLoss_measurable.comp ((hM n).const_mul (1-t) |>.add (hdM.const_mul t))
  · intro n
    filter_upwards [hp] with x hd0
    have hTd := mul_pos ht hd0
    have hL : t*d x≤entropyMix t (f n) d x := le_add_of_nonneg_left (mul_nonneg (by linarith) (h0 n x))
    simp only [extendedLogLoss,ite_eq_left hTd,ite_eq_left (hTd.trans_le hL)]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hTd hL))
  · exact (functionEntropy_scale π (hp.mono fun x hx=>⟨hx,hd1 x⟩) ht ht1.le).trans_ne
      (ENNReal.add_ne_top.mpr ⟨hdF,ENNReal.ofReal_ne_top⟩)
  · filter_upwards [hp,hT] with x hd0 hx
    have hT' : Tendsto (fun n=>entropyMix t (f n) d x) atTop (𝓝 (entropyMix t a d x)) :=
      (hx.const_mul _).add tendsto_const_nhds
    have hp' : 0<entropyMix t a d x := (mul_pos ht hd0).trans_le
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (h1 x)))
    have hC : ContinuousAt extendedLogLoss (entropyMix t a d x) := by
      refine ContinuousAt.congr (f:=fun y=>ENNReal.ofReal (-Real.log y)) ?_ ?_
      · exact ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hp'.ne').neg
      · filter_upwards [lt_mem_nhds hp'] with y hy
        exact (ite_eq_left hy).symm
    exact hC.tendsto.comp hT'

theorem functionEntropy_le_of_mixes
    {a d : X→ℝ} {f : ℕ→X→ℝ} {c : ℝ≥0∞}
    (hAM : Measurable a) (hDP : Measurable d)
    (hfM : ∀ n,Measurable (f n)) (hf0 : ∀ n x,0≤f n x)
    (ha0 : ∀ x,0≤a x) (ha1 : ∀ x,a x≤1) (haF : functionEntropy π a≠∞)
    (hd0 : ∀ x,0≤d x) (hd1 : ∀ x,d x≤1) (hdF : functionEntropy π d≠∞)
    (hT : ∀ᵐ x ∂π, Tendsto (fun n=>f n x) atTop (𝓝 (a x)))
    (hc : ∀ t : ℝ, 0<t → t<1 → ∀ n, c≤functionEntropy π (entropyMix t (f n) d)) :
    c≤functionEntropy π a := by
  have haP := functionEntropy_pos_ae π hAM haF
  have hBound (t : ℝ) (ht : 0<t) (ht1 : t<1) :
      c≤functionEntropy π a+ENNReal.ofReal (-Real.log (1-t)) := by
    have hLower : c≤functionEntropy π (entropyMix t a d) :=
      ge_of_tendsto' (functionEntropy_mix_aeLimit π hfM hDP hf0 ha0 hd1 hdF hT ht ht1) (hc t ht ht1)
    refine hLower.trans ?_
    rw [←functionEntropy_scale π (haP.mono fun x hx=>⟨hx,ha1 x⟩) (by linarith : 0<1-t) (by linarith : 1-t≤1)]
    unfold functionEntropy
    apply lintegral_mono_ae
    filter_upwards [haP] with x hx
    have hL : (1-t)*a x≤entropyMix t a d x := le_add_of_nonneg_right (mul_nonneg ht.le (hd0 x))
    have hp : 0<(1-t)*a x := mul_pos (by linarith) hx
    simp only [extendedLogLoss,ite_eq_left (hp.trans_le hL),ite_eq_left hp]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp hL))
  let t (n : ℕ) := entropyEps (n+1)
  have h₁ (n : ℕ) : t n<1 := by
    unfold t entropyEps
    apply (div_lt_one (by positivity)).mpr
    have hn : (0:ℝ)≤n := Nat.cast_nonneg _
    push_cast
    linarith
  have hZ : Tendsto t atTop (𝓝 0) := entropyEps_tendsto_zero.comp (tendsto_add_atTop_nat 1)
  have hLog : Tendsto (fun n=>ENNReal.ofReal (-Real.log (1-t n))) atTop (𝓝 0) := by
    have h₁' : Tendsto (fun n=>1-t n) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hZ
    have h₂ : Tendsto (fun n=> -Real.log (1-t n)) atTop (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).neg.tendsto.comp h₁'
    have h₃ : Tendsto (fun n=>ENNReal.ofReal (-Real.log (1-t n))) atTop (𝓝 (ENNReal.ofReal (-Real.log 1))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₂
    simpa only [Real.log_one,neg_zero,ENNReal.ofReal_zero] using h₃
  have hResult := (tendsto_const_nhds (x:=functionEntropy π a)).add hLog
  rw [add_zero] at hResult
  exact ge_of_tendsto' hResult (fun n=>hBound (t n) (entropyEps_pos _) (h₁ n))

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.functionEntropy_le_of_mixes
