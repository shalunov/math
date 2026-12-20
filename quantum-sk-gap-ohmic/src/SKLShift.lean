module
public import SKLRatio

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

variable {Z e : ℝ}

theorem l_tilt_le (hc : 0 < C) (hd : 0 < δ) (hw : 0 ≤ v)
    (hp : μ ≤ lBound v u C δ) (he : |e| ≤ δ) (m : ℝ) :
    mgf id μ m ≤ C * Real.exp (u*(m+e) + v*(m+e)^2/2) := by
  let G := gaussianReal u v.toNNReal
  have i : Integrable (fun x => Real.exp (m*x)) (lBound v u C δ) :=
    ((integrable_exp_mul_gaussianReal m).smul_measure ENNReal.ofReal_ne_top).mono_measure
      (l_small hc hd _ _)
  let f (x : ℝ) := Real.exp (m*x)
  have j : Integrable (fun x => C * Real.exp ((m+e)*x)) G :=
    (integrable_exp_mul_gaussianReal _).const_mul C
  have g : (∫ x, C * Real.exp ((m+e)*x) ∂G) = C * Real.exp (u*(m+e) + v*(m+e)^2/2) := by
    rw [integral_const_mul]
    change C * mgf id G (m+e) = _
    rw [mgf_gaussianReal (show HasLaw id (gaussianReal u v.toNNReal) G from ⟨measurable_id.aemeasurable, Measure.map_id⟩),
      Real.coe_toNNReal _ hw]
  rw [← g]
  refine (integral_mono_measure hp (f:=f) (Eventually.of_forall fun _ => (Real.exp_pos _).le) i).trans ?_
  rw [lBound,integral_withDensity_eq_integral_toReal_smul (f:=lWeight C δ) (by unfold lWeight;fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_mono_of_nonneg _ j
  · apply Eventually.of_forall
    intro x
    have hx : -(e*x) ≤ δ*|x| := (neg_le_abs _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right he (abs_nonneg _))
    simp only [lWeight,smul_eq_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ C*Real.exp (-δ*|x|)),f,
      mul_assoc,← Real.exp_add]
    gcongr
    nlinarith
  · exact Eventually.of_forall fun x =>
      mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

theorem l_lim_shift [F.NeBot] (hc : 0 < C) (hd : 0 < δ) (hv : 0 < v)
    (hw : Tendsto w F (𝓝 v)) (hp : ∀ᶠ k in F, P k ≤ lBound (w k) u C δ)
    (t : LapTest P ν (lBase v u C) F) (he : |e| ≤ δ) (m : ℝ) :
    mgf id ν m ≤ C * Real.exp (u*(m+e) + v*(m+e)^2/2) := by
  have a := t (fun x => Real.exp (m*x)) (by fun_prop) (l_base_exp _ _ _ _)
  have b := ((tendsto_const_nhds (x:=u*(m+e))).add
    ((hw.mul_const ((m+e)^2)).div_const 2)).rexp.const_mul C
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [hp,hw.eventually (lt_mem_nhds hv)] with k hk h
  exact l_tilt_le hc hd (le_of_lt h) hk he m

theorem l_ratio_decay [F.NeBot] (hc : 0 < C) (hd : 0 < δ) (hv : 0 < v)
    (hw : Tendsto w F (𝓝 v)) (hp : ∀ᶠ k in F, P k ≤ lBound (w k) u C δ)
    (t : LapTest P ν (lBase v u C) F) (hZ : 0 < Z) (he : |e| ≤ δ) (m : ℝ) :
    lRatio Z u v ν m ≤ Z*C * Real.exp (u*e + v*e^2/2 + v*e*m) := by
  refine (mul_le_mul_of_nonneg_left (l_lim_shift hc hd hv hw hp t he m)
    (by positivity : 0 ≤ Z*Real.exp (-u*m-v*m^2/2))).trans_eq ?_
  rw [show u*e + v*e^2/2 + v*e*m = (-u*m-v*m^2/2) + (u*(m+e) + v*(m+e)^2/2) by ring,
    Real.exp_add (-u*m-v*m^2/2) (u*(m+e) + v*(m+e)^2/2)]
  ring


theorem l_both [F.NeBot] (hc : 0 < C) (hd : 0 < δ) (hv : 0 < v)
    (hw : Tendsto w F (𝓝 v)) (hp : ∀ᶠ k in F, P k ≤ lBound (w k) u C δ)
    (t : LapTest P ν (lBase v u C) F) (hZ : 0 < Z) :
    Tendsto (lRatio Z u v ν) atTop (𝓝 0) ∧ Tendsto (lRatio Z u v ν) atBot (𝓝 0) := by
  have r (G : Filter ℝ) (e : ℝ) (he : |e| ≤ δ) (j : Tendsto (fun m => v*e*m) G atBot) :
      Tendsto (lRatio Z u v ν) G (𝓝 0) := by
    apply squeeze_zero (l_ratio_nonneg hZ _ _ _) (l_ratio_decay hc hd hv hw hp t hZ he)
    simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x:=u*e+v*e^2/2)).add_atBot j)).const_mul (Z*C))
  exact ⟨r atTop (-δ) (by simp [abs_of_pos hd]) (tendsto_id.const_mul_atTop_of_neg
    (mul_neg_of_pos_of_neg hv (neg_neg_of_pos hd))),
    r atBot δ (abs_of_pos hd).le (tendsto_id.const_mul_atBot (mul_pos hv hd))⟩

-- REPORTS
end SK
end
end
#check SK.l_tilt_le
#print axioms SK.l_tilt_le
#check SK.l_lim_shift
#print axioms SK.l_lim_shift
#check SK.l_ratio_decay
#print axioms SK.l_ratio_decay
#check SK.l_both
#print axioms SK.l_both
