module
public import SKCloneActualSiteExchange
public import SKCloneActualReplicaKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {Γ β : ℝ}

def clone_original_actual_empirical_moment {R ι : Type*} [Fintype ι]
    (β : ℝ) (r : ι→R) (p : R→History n) : ℝ :=
  (∑ j,cloneOriginalSiteMoment β r p j)/n

/-- Exact finite R102 same-sample site restoration against a
    bounded measurable test of the full original overlap panel.
    The empirical mean is inside the very same joint Gibbs sample.
    No conditional mean identity is assumed before this theorem. -/
theorem clone_actual_site_restoration_to_empirical {R ι : Type*} [Fintype R] [Fintype ι]
    (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern) (r : ι→R)
    (F : (R×R→Kern)→ℝ)
    (hF : Measurable (fun p : R→History n=>F (clone_original_full_overlap_panel β p)))
    {C : ℝ} (_hC : 0≤C) (hc : ∀ p : R→History n,|F (clone_original_full_overlap_panel β p)|≤C)
    (i : Fin n) :
    clone_original_annealed_site_test Γ β a K r
      (fun _ p=>F (clone_original_full_overlap_panel β p)) i =
      ∫ g : Sample n,∫ p : R→History n,
        F (clone_original_full_overlap_panel β p) * clone_original_actual_empirical_moment β r p
        ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) ∂disorder n := by
  let κ := cloneActualMarkedReplicasKernel (n:=n) R hΓ hβ a K
  let f (j : Fin n) (p : R→History n) := F (clone_original_full_overlap_panel β p) *
    cloneOriginalSiteMoment β r p j
  let E (j : Fin n) (g : Sample n) := ∫ p,f j p ∂κ g
  have hf (j : Fin n) : Measurable (f j) := hF.mul (clone_original_site_moment_meas β r j)
  have hbound (j : Fin n) (p : R→History n) : ‖f j p‖≤C := by
    rw [Real.norm_eq_abs,show f j p=F (clone_original_full_overlap_panel β p)*cloneOriginalSiteMoment β r p j from rfl,
      abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clone_original_site_moment_cap β r j p)).trans (hc p)
  have hi (j : Fin n) (g : Sample n) : Integrable (f j) (κ g) :=
    (integrable_const C).mono' (hf j).aestronglyMeasurable (Eventually.of_forall (hbound j))
  have hE (j : Fin n) : Integrable (E j) (disorder n) := by
    refine (integrable_const C).mono' ((hf j).stronglyMeasurable.integral_kernel (κ:=κ)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun g=>?_
    exact (norm_integral_le_integral_norm (f j)).trans
      ((integral_mono (hi j g).norm (integrable_const C) (hbound j)).trans_eq (by simp))
  have he (g : Sample n) :
      (∫ p : R→History n,F (clone_original_full_overlap_panel β p) *
        clone_original_actual_empirical_moment β r p ∂κ g) = (∑ j,E j g)/n := by
    simp_rw [clone_original_actual_empirical_moment,← mul_div_assoc,Finset.mul_sum]
    rw [integral_div]
    exact congrArg (fun z : ℝ=>z/n) (integral_finsetSum _ (fun j _=>hi j g))
  have heq (j : Fin n) : (∫ g,E j g ∂disorder n)=(∫ g,E i g ∂disorder n) :=
    clone_actual_overlap_conditional_site_numerator hΓ hβ a K r F j i
  change (∫ g,E i g ∂disorder n)=∫ g : Sample n,
    ∫ p : R→History n,F (clone_original_full_overlap_panel β p) *
      clone_original_actual_empirical_moment β r p ∂κ g ∂disorder n
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ (fun j _=>hE j)]
  simp_rw [heq]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have hn : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  field_simp

end SK
end
end
#print axioms SK.clone_site_actual_product_measure_meas
#print axioms SK.clone_actual_site_restoration_to_empirical
