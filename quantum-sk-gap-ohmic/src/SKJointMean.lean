module
public import SKPowerLogs

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def jointMean (Γ β γ : ℝ) (X : Kern) (I : Fin n → Fin m) (a : ℕ → ℝ) :=
  ∫ z, jointLog Γ β γ X I a z ∂(disorder m).prod (powerLaw n)

theorem joint_mean_meas (hg : 0 ≤ Γ) (hb : 0 < β) (γ : ℝ) (X : Kern) (I : Fin n → Fin m) :
    Measurable (jointMean Γ β γ X I) :=
  (joint_log_meas hg hb γ X I).stronglyMeasurable.integral_prod_right.measurable

theorem joint_mean_fresh (hn : 0 < n) (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) :
    jointMean Γ β γ X (id : Fin n → _) a = n*commonPressure n Γ β γ a X := by
  rw [commonPressure,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
  rfl

theorem joint_mean_flip (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) (I : Fin n → Fin m) :
    jointMean Γ β γ X I a =
    ∫ h, (∫ g, markedLog Γ β X (pickedSum I β γ a h) g ∂disorder m) ∂powerLaw n :=
  integral_prod_symm _ (joint_log_int hg hb hn γ ha X I)

theorem joint_mean_split (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) (I : Fin n → Fin m) :
    ∀ᵐ g ∂disorder m, (∫ h, jointLog Γ β γ X I a (g,h) ∂powerLaw n) =
      Real.log (volumeZ Γ β 1 (-(β^2/4)) X g) +
      ∫ h, Real.log (expoZ (correctedLaw Γ β X g) (pickedSum I β γ a h)) ∂powerLaw n := by
  filter_upwards [(joint_log_int hg hb hn γ ha X I).prod_right_ae] with g j
  let c := Real.log (volumeZ Γ β 1 (-(β^2/4)) X g)
  have e := integral_sub j (integrable_const (μ:=powerLaw n) c)
  rw [integral_const,probReal_univ,one_smul] at e
  rw [← sub_eq_iff_eq_add',← e]
  apply integral_congr_ae
  filter_upwards [(common_average hn).1] with h r
  rw [joint_log_split hg hb hn γ ha X I g r]
  exact add_sub_cancel_left _ _

-- REPORTS
end SK
end
end
#check SK.joint_mean_meas
#print axioms SK.joint_mean_meas
#check SK.joint_mean_fresh
#print axioms SK.joint_mean_fresh
#check SK.joint_mean_flip
#print axioms SK.joint_mean_flip
#check SK.joint_mean_split
#print axioms SK.joint_mean_split
