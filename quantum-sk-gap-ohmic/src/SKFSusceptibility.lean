module
public import SKFSiteVariance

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


theorem mean_square_tame (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    Tame (fun y => (printedTerminalMean Γ β X q y)^2) :=
  tame_sq ⟨(continuous_iff_continuousAt.mpr
    (fun y => (original_terminal_mean_derivative hg hb X q y).continuousAt)).measurable,
    1,fun y => (printed_terminal_mean_strict hg hb X q y).le⟩

theorem site_slope_tame (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    Tame (deriv (printedTerminalMean Γ β X q)) := by
  rw [show deriv (printedTerminalMean Γ β X q) = _ from funext (conditional_slope hg hb X q)]
  exact tame_sub ⟨(tested_cont hg hb _ _ _).measurable,_,tested_bound hg hb _ _ _⟩
    (mean_square_tame hg hb X q)

theorem averaged_strict (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ)
    (ν : ProbabilityMeasure ℝ) :
    0 < ∫ y, deriv (printedTerminalMean Γ β X q) y ∂ν.toMeasure := by
  have h := strict_site_variance hg hb X q
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => (h y).le)
    (tame_int (site_slope_tame hg hb X q))]
  rw [show Function.support (deriv (printedTerminalMean Γ β X q)) = Set.univ from
    Set.eq_univ_of_forall (fun y => (h y).ne'),measure_univ]
  exact zero_lt_one

variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}
variable {η : ℝ → ProbabilityMeasure ℝ}

theorem sk_marked_susceptibility (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) η) :
    let X := shiftedMark (β^2/4) 0 D
    let q := z.val
    let dD := inner ℝ (probeMark hb 0) D
    let ν := (η q).toMeasure
    dD - q = (∫ y, clockVar (conditionalSite Γ β X q y) (timeMean β 0) ∂ν) ∧
    q < dD ∧ β * (dD-q) = (∫ y, β * deriv (printedTerminalMean Γ β X q) y ∂ν) ∧
    β * (dD-q) ≤ 1 ∧ (∫ y, (β * deriv (printedTerminalMean Γ β X q) y)^2 ∂ν) ≤ 1 := by
  intro X q dD ν
  have h := actual_heat_flow a p
  have l := (selected_minimum hg hb e d s).1.le
  have c := forward_minimizer a p l
  have r := (moment_contact hg hb p h c _ (support_top p)).2
  rw [moment_terminal hg hb h ⟨le_rfl,z.property.2⟩] at r
  have j := selected_diagonal_test hg hb e d s p a (probeMark hb 0)
  have t : Tame (testedSite Γ β X (probeMark hb 0) q) :=
    ⟨(tested_cont hg hb _ _ _).measurable,_,tested_bound hg hb _ _ _⟩
  let f := deriv (printedTerminalMean Γ β X q)
  have m : (∫ y, f y ∂ν) = dD - q := by
    simp_rw [f,conditional_slope hg hb]
    rw [integral_sub (tame_int t) (tame_int (mean_square_tame hg hb X q)),j,r]
  have v := forward_stability a p l
  refine ⟨?_,sub_pos.mp (m ▸ averaged_strict hg hb X q (η q)),?_,?_,?_⟩
  · simp_rw [← conditional_variance hg hb]; exact m.symm
  · rw [integral_const_mul,m]
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,one_pow,← m]
    exact (mul_le_mul_of_nonneg_left (sq_integral_le (site_slope_tame hg hb X q) ν)
      (sq_nonneg _)).trans v
  · simp_rw [mul_pow,integral_const_mul]
    exact v

-- REPORTS
end SK
end
end
#check SK.mean_square_tame
#print axioms SK.mean_square_tame
#check SK.site_slope_tame
#print axioms SK.site_slope_tame
#check SK.averaged_strict
#print axioms SK.averaged_strict
#check SK.sk_marked_susceptibility
#print axioms SK.sk_marked_susceptibility
