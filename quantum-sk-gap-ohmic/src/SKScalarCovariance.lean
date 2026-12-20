module
public import SKStaticCoordinate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def staticSquare (β : ℝ) (μ : Measure (History n)) :=
  ∫ z, staticCoord β z^2 ∂μ.prod μ

def staticSite (Γ β t : ℝ) (g : Sample n) :=
  staticSquare β (coupledLaw Γ β t g)

def staticMoment (Γ β t : ℝ) (n : ℕ) :=
  ∫ g, staticSite Γ β t g ∂disorder n

theorem static_correlation (β : ℝ) (μ : Measure (History n)) [IsProbabilityMeasure μ] :
    staticSquare β μ = (∑ i, ∑ j, (∫ p, timeMean β i p * timeMean β j p ∂μ)^2) / n^2 := by
  let f := fun (i j : Fin n) (p : History n) => timeMean β i p * timeMean β j p
  have r (z : Replicas n) : staticCoord β z ^ 2 =
      (∑ i, ∑ j, f i j z.1 * f i j z.2) / n^2 := by
    rw [static_formula,div_pow,sq,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by unfold f;ring
  have a (i j : Fin n) : Integrable (f i j) μ :=
    tame_int (tame_mul (mean_tame β i) (mean_tame β j))
  simp_rw [staticSquare,r]
  rw [integral_div,integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (a i j).mul_prod (a i j)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (a i j).mul_prod (a i j)]
  exact sum_congr rfl fun j _ => (integral_prod_mul (f i j) (f i j)).trans (sq _).symm

theorem static_integrable (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℝ) (n : ℕ) :
    Integrable (staticSite Γ β t) (disorder n) := by
  have := free_prob hg hb n
  have w (g : Sample n) := coupled_prob hg hb t g
  have eq (g : Sample n) : staticSite Γ β t g =
      (∑ i, ∑ j, (gAvg (freeLoops n Γ β) 0 (siteLoad β) (fun _ => t) 0
        (fun p => timeMean β i p * timeMean β j p) g)^2) / n^2 := by
    have := w g
    simp_rw [coupled_mean hg hb,staticSite,static_correlation]
  rw [funext eq]
  apply Integrable.div_const
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    tame_int (tame_sq (g_avg_tame (tame_const 0) (site_tame β) _ _
      (tame_mul (mean_tame β i) (mean_tame β j))))

theorem pair_integrable (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (t : ℝ) :
    Integrable (crossSiteSq Γ β t) (disorder n) := by
  have := free_prob hg hb n
  have a (i : Bond n) : Tame (loadAvg Γ β t i) :=
    g_avg_tame (tame_const 0) (site_tame β) _ _ (site_tame β i)
  have h (g : Sample n) : crossSiteSq Γ β t g = (∑ i, (loadAvg Γ β t i g)^2) / (n*(β^2/2)) := by
    simp only [sq (loadAvg ..),load_replica hg hb hn,mul_div_cancel_left₀ _ (by positivity :
      (n:ℝ)*(β^2/2) ≠ 0)]
  rw [funext h]
  exact (integrable_finsetSum _ fun i _ => tame_int (tame_sq (a i))).div_const _

-- REPORTS
end SK
end
end
#check SK.static_correlation
#print axioms SK.static_correlation
#check SK.static_integrable
#print axioms SK.static_integrable
#check SK.pair_integrable
#print axioms SK.pair_integrable
