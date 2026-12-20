module
public import SKContinuumPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem integrate_action (hn : 0 < n) (β l a : ℝ) (K : Kern) (p : History n) :
    (∫ g, pathWeight β l a K g p ∂disorder n) =
      Real.exp (n * markTerm β (a+l^2*β^2/4) K p) := by
  simp only [pathWeight,Real.exp_add]
  rw [integral_mul_const,action_laplace hn,← Real.exp_add]
  unfold markTerm
  congr 1;ring

theorem action_marked_int (hn : 0 < n) (β l a : ℝ) (K : Kern) (p : History n) :
    Integrable (fun g => pathWeight β l a K g p) (disorder n) := by
  by_contra h
  exact (Real.exp_pos _).ne' ((integrate_action hn β l a K p).symm.trans (integral_undef h))

set_option maxHeartbeats 500000 in
theorem weight_fubini (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (K : Kern) :
    Integrable (Function.uncurry (pathWeight β l a K))
      ((disorder n).prod (freeLoops n Γ β)) := by
  have := free_prob hg hb n
  apply (integrable_prod_iff' (weight_joint n β l a K).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (action_marked_int hn β l a K),?_⟩
  have h (g : Sample n) (p : History n) :
      ‖pathWeight β l a K g p‖ = pathWeight β l a K g p :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  apply (weight_int hg hb 0 (a+l^2*β^2/4) K (0 : Sample n)).congr
  filter_upwards with p
  change Real.exp (0 * _ + _) = ∫ g, ‖pathWeight β l a K g p‖ ∂disorder n
  rw [zero_mul,zero_add]
  simp_rw [h,integrate_action hn]

theorem volume_int (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l a : ℝ) (K : Kern) :
    Integrable (volumeZ Γ β l a K) (disorder n) :=
  by have := free_prob hg hb n;exact (weight_fubini hn hg hb l a K).integral_prod_left

theorem corrected_average (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l : ℝ) (K : Kern) :
    (∫ g, markedW Γ β l K g ∂disorder n) =
      ∫ p, Real.exp (n * inner ℝ K (Qblock β p)) ∂freeLoops n Γ β := by
  have := free_prob hg hb n
  unfold markedW volumeZ
  rw [integral_integral_swap (weight_fubini hn hg hb l _ K)]
  simp only [integrate_action hn,neg_add_cancel,markTerm,zero_mul,add_zero]

theorem corrected_normalized (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (l : ℝ) :
    (∫ g, markedW Γ β l 0 g ∂disorder n) = 1 := by
  have := free_prob hg hb n
  simp [corrected_average hn hg hb]

theorem added_gaussian (hn : 0 < n) (β l : ℝ) {c₀ : ℝ} (hc : 0 ≤ c₀)
    (K : Kern) (g : Sample n) (p : History n) :
    (∫ g', Real.exp (l * Gaction β g p + Real.sqrt c₀ * Gaction β g' p +
      n * inner ℝ K (Qblock β p)) ∂disorder n) = pathWeight β l (c₀*β^2/4) K g p := by
  simp_rw [Real.exp_add,integral_mul_const,integral_const_mul,action_laplace hn]
  rw [Real.sq_sqrt hc,← Real.exp_add,← Real.exp_add,pathWeight,markTerm]
  congr 1;ring

-- REPORTS
end SK
end
end
#check SK.integrate_action
#print axioms SK.integrate_action
#check SK.action_marked_int
#print axioms SK.action_marked_int
#check SK.weight_fubini
#print axioms SK.weight_fubini
#check SK.volume_int
#print axioms SK.volume_int
#check SK.corrected_average
#print axioms SK.corrected_average
#check SK.corrected_normalized
#print axioms SK.corrected_normalized
#check SK.added_gaussian
#print axioms SK.added_gaussian
