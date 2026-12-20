module
public import SKCommonSplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def retained (β γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) (p : History (n+1)) :=
  (n:ℝ)^γ * ∑' k : ℕ, (1/2:ℝ)^(k+1)*a k*
    tensorForm (fun _ i => timeMean β (Fin.castAdd 1 i) p) (h k)

def railMean (i : Fin n) (x : Rail n) := ∫ t, s (unrollRail x t) i ∂clock
def railRetained (γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) (x : Rail (n+1)) :=
  (n:ℝ)^γ * ∑' k : ℕ, (1/2:ℝ)^(k+1)*a k*
    tensorForm (fun _ i => railMean (Fin.castAdd 1 i) x) (h k)

theorem rail_mean_meas (i : Fin n) : Measurable (railMean i) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_of_finite (fun x : Cube n => s x i)).comp (unrollRail_joint n)).stronglyMeasurable

theorem retained_meas (γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) : Measurable (railRetained γ a h) := by
  unfold railRetained tensorForm multiCoeff
  refine measurable_const.mul (Measurable.tsum fun k => measurable_const.mul ?_)
  exact Finset.measurable_fun_sum _ fun u _ => (Finset.measurable_fun_prod _
    fun j _ => (rail_mean_meas _).div_const _).mul_const _

theorem retained_whole (hb : 0 ≤ β) (γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n)
    (p : History (n+1)) :
    railRetained γ a h (rail β p) = retained β γ a h p := by
  have e (i : Fin (n+1)) : railMean i (rail β p) = timeMean β i p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact congrArg (fun x => s x i) (unrollRail_rail hb p ⟨ht.1.le,ht.2⟩)
  simp only [railRetained,e,retained]

theorem retained_split (hb : 0 ≤ β) (γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n)
    (p : Duo n 1) :
    railRetained γ a h (stitch β p) = commonTilt β γ a h p.1 := by
  have e (i : Fin n) : railMean (Fin.castAdd 1 i) (stitch β p) = timeMean β i p.1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [unrollRail_stitch hb p ⟨ht.1.le,ht.2⟩]
    simp [s,spin,tensorSite]
  simp only [railRetained,e,commonTilt,commonTerm,tensorSource]

-- REPORTS
end SK
end
end
#check SK.rail_mean_meas
#print axioms SK.rail_mean_meas
#check SK.retained_meas
#print axioms SK.retained_meas
#check SK.retained_whole
#print axioms SK.retained_whole
#check SK.retained_split
#print axioms SK.retained_split
