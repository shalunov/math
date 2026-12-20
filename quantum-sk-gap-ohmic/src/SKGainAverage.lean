module
public import SKReplacement

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def tensorGain (n : ℕ) (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) :=
  ∫ h, fixedGain Γ β X (commonTilt β γ a h) ∂powerLaw n

theorem tensor_gain_fubini (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    Integrable (fun h => fixedGain Γ β X (commonTilt β γ a h)) (powerLaw n) ∧
    tensorGain n Γ β γ X a =
      jointMean Γ β γ X (Fin.castAdd 1 : Fin n → _) a -
      jointMean Γ β γ X (id : Fin n → _) a + β^2/(4*((n:ℝ)+1)) := by
  have j := joint_log_int hg hb hn γ ha X (Fin.castAdd 1)
  have k := joint_log_int hg hb hn γ ha X id
  let c := β^2/(4*((n:ℝ)+1))
  let f (h : PowerDraw n) := ∫ g, jointLog Γ β γ X (Fin.castAdd 1) a (g,h) ∂disorder (n+1)
  let d (h : PowerDraw n) := ∫ g, jointLog Γ β γ X id a (g,h) ∂disorder n
  have ff : Integrable f (powerLaw n) := j.integral_prod_right
  have dd : Integrable d (powerLaw n) := k.integral_prod_right
  have e : (fun h => fixedGain Γ β X (commonTilt β γ a h)) =ᵐ[powerLaw n] fun h => f h-d h+c := by
    filter_upwards [same_bath_increment hg hb hn X γ ha] with h v
    exact (sub_eq_iff_eq_add.mp v.symm)
  refine ⟨((ff.sub dd).add (integrable_const c)).congr e.symm,?_⟩
  rw [tensorGain,integral_congr_ae e,integral_add (show Integrable (fun h => f h-d h) (powerLaw n) from ff.sub dd) (integrable_const _),
    integral_sub ff dd,integral_const,probReal_univ,one_smul,jointMean,jointMean,
    integral_prod_symm _ j,integral_prod_symm _ k]

theorem tensor_gain_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    |tensorGain n Γ β γ X a - (jointMean Γ β γ X (id : Fin (n+1) → _) a -
      jointMean Γ β γ X (id : Fin n → _) a) - β^2/(4*((n:ℝ)+1))| ≤ 16*(n:ℝ)^(2*γ-1) := by
  rw [(tensor_gain_fubini hg hb hn γ ha X).2]
  convert retained_cost hg hb hn h ha X using 2
  ring

-- REPORTS
end SK
end
end
#check SK.tensor_gain_fubini
#print axioms SK.tensor_gain_fubini
#check SK.tensor_gain_cost
#print axioms SK.tensor_gain_cost
