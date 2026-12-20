module
public import SKQuenchedCoupling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def loadAvg (Γ β l : ℝ) (i : Bond n) :=
  gAvg (freeLoops n Γ β) 0 (siteLoad β) (fun _ => l) 0 (siteLoad β i)
def loadSqAvg (Γ β l : ℝ) (i : Bond n) :=
  gAvg (freeLoops n Γ β) 0 (siteLoad β) (fun _ => l) 0
    (fun p => siteLoad β i p * siteLoad β i p)

theorem load_diag (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) (g : Sample n) :
    ∑ i, loadSqAvg Γ β l i g = n * (β^2/2) * sameSiteSq Γ β l g := by
  have := coupled_prob hg hb l g
  simp_rw [loadSqAvg,coupled_mean hg hb]
  rw [← integral_finsetSum _ (fun i _ => tame_int (tame_mul (site_tame β i) (site_tame β i))),
    sameSiteSq,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => clockCoeff_product hn β p p)

theorem load_replica (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) (g : Sample n) :
    ∑ i, loadAvg Γ β l i g * loadAvg Γ β l i g = n * (β^2/2) * crossSiteSq Γ β l g := by
  have := coupled_prob hg hb l g
  let ν := coupledLaw Γ β l g
  have u (i : Bond n) : Integrable (siteLoad β i) ν := tame_int (site_tame β i)
  have j (i : Bond n) : loadAvg Γ β l i g * loadAvg Γ β l i g =
      ∫ p, siteLoad β i p * loadAvg Γ β l i g ∂ν := by
    rw [integral_mul_const]
    exact congrArg (fun a => a * loadAvg Γ β l i g) (coupled_mean hg hb l g _)
  simp_rw [j]
  rw [← integral_finsetSum _ (fun i _ => (u i).mul_const _),crossSiteSq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp_rw [loadAvg,coupled_mean hg hb,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (u i).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun q => clockCoeff_product hn β p q)

theorem avg_var_mean (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) :
    (∫ g, ∑ i, gVar (freeLoops n Γ β) 0 (siteLoad β) (fun _ => l) 0 i g ∂white (Bond n)) =
      n * (β^2/2) * (sameMoment Γ β l n - pairMoment Γ β l n) := by
  have := free_prob hg hb n
  have a (i : Bond n) : Tame (loadAvg Γ β l i) :=
    g_avg_tame (tame_const 0) (site_tame β) _ _ (site_tame β i)
  have d (i : Bond n) : Tame (loadSqAvg Γ β l i) :=
    g_avg_tame (tame_const 0) (site_tame β) _ _ (tame_mul (site_tame β i) (site_tame β i))
  change (∫ g, ∑ i, (loadSqAvg Γ β l i g - loadAvg Γ β l i g * loadAvg Γ β l i g) ∂disorder n) = _
  simp only [Finset.sum_sub_distrib]
  rw [integral_sub (tame_int (tame_sum d)) (tame_int
    (tame_sum (F:=fun i g => loadAvg Γ β l i g * loadAvg Γ β l i g)
      (fun i => tame_mul (a i) (a i))))]
  simp_rw [load_diag hg hb hn,load_replica hg hb hn,integral_const_mul]
  rw [mul_sub];rfl

theorem amplitude_derivative (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (l : ℝ) :
    HasDerivAt (ampPress n Γ β)
      (β^2*l/2 * (sameMoment Γ β l n - pairMoment Γ β l n)) l := by
  have := free_prob hg hb n
  have d := g_value_diff (μ:=freeLoops n Γ β) (tame_const 0) (site_tame β)
    (A:=fun t _ => t) (C:=fun _ _ => 0) (U:=fun _ _ => 1) (W:=fun _ _ => 0)
    (fun t _ => hasDerivAt_id' t) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const) (fun _ => continuous_const) l
  rw [slope_parts (tame_const 0) (site_tame β)] at d
  simp only [one_mul,zero_mul,add_zero,← Finset.mul_sum,integral_const_mul] at d
  erw [avg_var_mean hg hb hn l] at d
  rw [funext (amp_formula n Γ β)]
  convert d.div_const (n:ℝ) using 1
  all_goals try rfl
  field_simp

-- REPORTS
end SK
end
end
#check SK.load_diag
#print axioms SK.load_diag
#check SK.load_replica
#print axioms SK.load_replica
#check SK.avg_var_mean
#print axioms SK.avg_var_mean
#check SK.amplitude_derivative
#print axioms SK.amplitude_derivative
