module
public import SKGDeficit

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

def lWeight (C δ y : ℝ) := ENNReal.ofReal (C * Real.exp (-δ * |y|))

def lBound (v u C δ : ℝ) : Measure ℝ :=
  (gaussianReal u v.toNNReal).withDensity (lWeight C δ)

def lBase (v u C : ℝ) : Measure ℝ :=
  ENNReal.ofReal (C*2) • gaussianReal u (2*v).toNNReal

theorem l_pdf {a b : ℝ≥0} (ha : 0 < (a:ℝ)) (hab : a ≤ b) (r : (b:ℝ) ≤ 4*a)
    (u x : ℝ) : gaussianPDFReal u a x ≤ gaussianPDFReal u b x * 2 := by
  have i : (a:ℝ) ≤ b := hab
  have j := ha.trans_le i
  have p : 0 < 2 * Real.pi * a := by positivity
  have q : 0 < 2 * Real.pi * b := by positivity
  have k : Real.sqrt (2 * Real.pi * b) ≤ 2 * Real.sqrt (2 * Real.pi * a) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.le,Real.sq_sqrt q.le]
    nlinarith [mul_le_mul_of_nonneg_left r Real.pi_pos.le]
  have l : (Real.sqrt (2 * Real.pi * (a:ℝ)))⁻¹ ≤
      (Real.sqrt (2 * Real.pi * (b:ℝ)))⁻¹ * 2 := by
    rw [inv_eq_one_div,inv_eq_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using k
  unfold gaussianPDFReal
  rw [mul_right_comm _ (Real.exp _) (2:ℝ)]
  refine mul_le_mul l (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem l_gauss {a b : ℝ≥0} (ha : 0 < (a:ℝ)) (hab : a ≤ b) (r : (b:ℝ) ≤ 4*a)
    (u : ℝ) : gaussianReal u a ≤ ENNReal.ofReal 2 • gaussianReal u b := by
  have h : a ≠ 0 := ne_of_gt (show 0 < a from ha)
  have j := (lt_of_lt_of_le (show 0 < a from ha) hab).ne'
  rw [gaussianReal_of_var_ne_zero u h,gaussianReal_of_var_ne_zero u j,
      ← withDensity_const, ← withDensity_mul _ (measurable_gaussianPDF u b) measurable_const]
  apply withDensity_mono
  filter_upwards with x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (l_pdf ha hab r u x)

theorem l_small (hc : 0 < C) (hd : 0 < δ) (v u : ℝ) :
    lBound v u C δ ≤ ENNReal.ofReal C • gaussianReal u v.toNNReal := by
  rw [lBound,← withDensity_const]
  apply withDensity_mono
  filter_upwards with y
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (abs_nonneg _))))

theorem l_dom (hc : 0 < C) (hd : 0 < δ) (hv : 0 < v) (hw : Tendsto w F (𝓝 v)) (u : ℝ) :
    ∀ᶠ k in F, lBound (w k) u C δ ≤ lBase v u C := by
  filter_upwards [hw.eventually (lt_mem_nhds (show v/2 < v by linarith)),
    hw.eventually (gt_mem_nhds (show v < 2*v by linarith))] with k a b
  have p : 0 < w k := by linarith
  have g := l_gauss (a:=(w k).toNNReal) (b:=(2*v).toNNReal)
    (by rwa [Real.coe_toNNReal _ p.le]) (Real.toNNReal_mono b.le)
    (by rw [Real.coe_toNNReal _ p.le,Real.coe_toNNReal _ (by positivity : 0 ≤ 2*v)];linarith) u
  apply (l_small hc hd _ _).trans
  rw [lBase,ENNReal.ofReal_mul hc.le,← smul_smul]
  exact Measure.le_iff.mpr fun S _ => by
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (g S) _

theorem l_base_finite (v u C : ℝ) : IsFiniteMeasure (lBase v u C) := by
  constructor
  simp [lBase,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_lt_top]

theorem l_base_exp (v u C m : ℝ) :
    Integrable (fun x => Real.exp (m*x)) (lBase v u C) :=
  (integrable_exp_mul_gaussianReal m).smul_measure ENNReal.ofReal_ne_top

-- REPORTS
end SK
end
end
#check SK.l_pdf
#print axioms SK.l_pdf
#check SK.l_gauss
#print axioms SK.l_gauss
#check SK.l_small
#print axioms SK.l_small
#check SK.l_dom
#print axioms SK.l_dom
#check SK.l_base_finite
#print axioms SK.l_base_finite
#check SK.l_base_exp
#print axioms SK.l_base_exp
