module
public import SKTGapEnd

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem terminal_meas_one (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (t : ℝ) :
    Measurable (terminalLog Γ β X t) := by
  rw [printed_terminal_eq]
  exact (continuous_iff_continuousAt.mpr
    fun x => (scalar_terminal_actual_mean hg hb X t x).continuousAt).measurable

theorem terminal_joint_limit (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {a b : ℕ → ℝ} {y : ℝ} (e : Tendsto a atTop (𝓝 q)) (v : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun k => terminalLog Γ β X (a k) (b k)) atTop (𝓝 (terminalLog Γ β X q y)) := by
  have f : Continuous (terminalLog Γ β X q) := by
    rw [printed_terminal_eq]
    exact continuous_iff_continuousAt.mpr
      fun x => (scalar_terminal_actual_mean hg hb X q x).continuousAt
  have j := ((e.sub_const q).abs).const_mul (β^2/2)
  rw [sub_self,abs_zero,mul_zero] at j
  have h := squeeze_zero (fun _ => abs_nonneg _)
    (fun k => terminal_time_lip hg hb X (a k) q (b k)) j
  have l := (f.tendsto _).comp v
  apply tendsto_iff_dist_tendsto_zero.mpr
  have u := h.add (tendsto_iff_dist_tendsto_zero.mp l)
  rw [add_zero] at u
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
    simpa only [Real.dist_eq,Function.comp_apply] using
      dist_triangle (terminalLog Γ β X (a k) (b k)) (terminalLog Γ β X q (b k))
        (terminalLog Γ β X q y)) u

theorem cut_mark_bound (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (t q : ℝ)
    (h : s ∈ Set.Icc t q) :
    belowMark (fun y => (|terminalLog Γ β X q 0| + β^2/2*(q-t)) + cutSigma β t q * |y|)
      (gaussianMark (terminalLog Γ β X s) (cutSigma β t s)) := by
  have e : controlledLog |terminalLog Γ β X s 0| (terminalLog Γ β X s) := by
    refine ⟨terminal_meas_one hg hb X _, fun y => ?_⟩
    rw [printed_terminal_eq,add_comm]
    exact terminal_linear hg hb X s y
  have b := heat_control e (cutSigma β t s)
  refine ⟨b.1,fun x y => (b.2 x y).trans ?_⟩
  dsimp only
  apply add_le_add le_rfl
  apply add_le_add
  · have m := terminal_time_lip hg hb X s q 0
    rw [abs_sub_comm s q,abs_of_nonneg (sub_nonneg.mpr h.2)] at m
    have w := (abs_sub_abs_le_abs_sub _ _).trans m
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left h.1 q)
      (by positivity : 0 ≤ β^2/2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold cutSigma
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 t) (sq_nonneg _))

-- REPORTS
end SK
end
end
#check SK.terminal_meas_one
#print axioms SK.terminal_meas_one
#check SK.terminal_joint_limit
#print axioms SK.terminal_joint_limit
#check SK.cut_mark_bound
#print axioms SK.cut_mark_bound
