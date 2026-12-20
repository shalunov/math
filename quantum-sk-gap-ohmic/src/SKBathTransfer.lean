module
public import SKReplicaCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem corrected_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Sample n) :
    IsProbabilityMeasure (correctedLaw Γ β X g) := bath_prob hg hb .. 

theorem bath_cost (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n)
    (l : Real.exp (-(n*δ)) ≤ bathRatio Γ β K D g) :
    Costs (correctedLaw Γ β (shiftedMark (β^2/4) K D) g) (tiltedPathLaw Γ β K g) (n*δ) := by
  intro A m
  have t := (mul_le_mul_of_nonneg_right l measureReal_nonneg).trans
    (bath_cut hg hb K D g m (fun p _ => penalty_unit β D p))
  rw [one_mul] at t
  rwa [← mul_le_mul_iff_right₀ (Real.exp_pos (-(n*δ))),← mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul]

theorem mark_cost (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (g : Sample n) :
    Costs (tiltedPathLaw Γ β K g) (gibbsLoops (energy g) Γ β) (2*n*‖K‖) := by
  intro A m
  rw [tilted_real hg hb K g m,div_le_iff₀ (volume_pos hg hb ..)]
  simpa only [abs_zero,add_zero] using tilted_cut hg hb g K 0 m

def farBath (β ε : ℝ) (D : Kern) (n : ℕ) :=
  {p : History n | ε^2 < ‖D-Qblock β p‖^2}

theorem far_bath_meas (β ε : ℝ) (D : Kern) (n : ℕ) :
    MeasurableSet (farBath β ε D n) :=
  measurableSet_lt measurable_const (bath_distance n β D)

theorem bath_diag (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n)
    (l : Real.exp (-(n*δ)) ≤ bathRatio Γ β K D g) (ε : ℝ) :
    (correctedLaw Γ β (shiftedMark (β^2/4) K D) g).real (farBath β ε D n) ≤
      Real.exp (-(n*(β^2/4*ε^2-δ))) := by
  have := tilted_prob hg hb K g
  have r : (tiltedPathLaw Γ β K g).real (farBath β ε D n) ≤ 1 := by
    simp
  have b (p) (h : p ∈ farBath β ε D n) :
      bathPenalty β D p ≤ Real.exp (-(n*(β^2/4)*ε^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity)))
  have u := (mul_le_mul_of_nonneg_right l measureReal_nonneg).trans
    ((bath_cut hg hb K D g (far_bath_meas β ε D n) b).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le r))
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-(n*δ))),← Real.exp_add,
    show -(n*δ) + -(n*(β^2/4*ε^2-δ)) = -(n*(β^2/4)*ε^2) by ring]
  exact u

theorem contact_transfer (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) (hd : 0 < δ) :
    ∃ B : ∀ n, Set (Sample n), SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
      let μ := correctedLaw Γ β (shiftedMark (β^2/4) K D) g
      let ν := tiltedPathLaw Γ β K g
      (∀ A, (μ.prod μ).real A ≤ Real.exp (2*(n*δ)) * (ν.prod ν).real A) ∧
      (∀ u, μ.real (farBath β u D n) ≤ Real.exp (-(n*(β^2/4*u^2-δ)))) := by
  obtain ⟨B,b,t⟩ := good_contact hg hb d hd
  refine ⟨B,b,?_⟩
  filter_upwards [t] with n j g a
  have := tilted_prob hg hb K g
  have := corrected_prob hg hb (shiftedMark (β^2/4) K D) g
  exact ⟨cost_prod (bath_cost hg hb g (j g a)),bath_diag hg hb g (j g a)⟩

-- REPORTS
end SK
end
end
#check SK.corrected_prob
#print axioms SK.corrected_prob
#check SK.bath_cost
#print axioms SK.bath_cost
#check SK.mark_cost
#print axioms SK.mark_cost
#check SK.far_bath_meas
#print axioms SK.far_bath_meas
#check SK.bath_diag
#print axioms SK.bath_diag
#check SK.contact_transfer
#print axioms SK.contact_transfer
