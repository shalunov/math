module
public import SKFixedMark

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n k : ℕ} {β Γ : ℝ}

abbrev TensorIndex (n k : ℕ) := Fin k → Fin n
abbrev TensorSample (n k : ℕ) := TensorIndex n k → ℝ
def tensorLaw (n k : ℕ) : Measure (TensorSample n k) :=
  Measure.pi fun _ => gaussianReal 0 1
instance (n k : ℕ) : IsProbabilityMeasure (tensorLaw n k) := by unfold tensorLaw;infer_instance

def multiCoeff (x : Fin k → Fin n → ℝ) (u : TensorIndex n k) :=
  ∏ j, x j (u j) / Real.sqrt n
def tensorForm (x : Fin k → Fin n → ℝ) (g : TensorSample n k) :=
  ∑ u, multiCoeff x u * g u
def tensorSource (β : ℝ) (g : TensorSample n k) (p : History n) :=
  tensorForm (fun _ i => timeMean β i p) g

theorem tensor_dot (x y : Fin k → Fin n → ℝ) :
    ∑ u, multiCoeff x u * multiCoeff y u =
      ∏ j, (∑ i, x j i * y j i) / (n:ℝ) := by
  simp only [multiCoeff,← Finset.prod_mul_distrib,div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg n),Finset.sum_div]
  exact (Fintype.prod_sum (κ:=fun _ : Fin k => Fin n)
    (fun j i => x j i * y j i / (n:ℝ))).symm

theorem scalar_tensor (k : ℕ) (β : ℝ) (z : Replicas n) :
    ∑ u : TensorIndex n k, multiCoeff (fun _ i => timeMean β i z.1) u *
        multiCoeff (fun _ i => timeMean β i z.2) u = staticCoord β z ^ k := by
  rw [tensor_dot,static_formula]
  simp [div_pow]

theorem tensor_mgf (a : TensorSample n k) :
    (∫ g, Real.exp (∑ u, a u * g u) ∂tensorLaw n k) =
      Real.exp ((∑ u, a u ^ 2) / 2) := by
  have h (u : TensorIndex n k) :
      (∫ z : ℝ, Real.exp (a u * z) ∂gaussianReal 0 1) = Real.exp (a u ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a u)
  simp only [tensorLaw, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun u (z : ℝ) => Real.exp (a u * z)), Finset.sum_div,
    Real.exp_sum]
  exact prod_congr rfl fun u _ => h u

theorem scalar_tensor_mgf (g : TensorSample n k) (β : ℝ) (p : History n) :
    Measurable (tensorSource β g) ∧
    (∫ h, Real.exp (tensorSource β h p) ∂tensorLaw n k) =
      Real.exp (staticCoord β (p,p)^k / 2) := by
  constructor
  · unfold tensorSource tensorForm multiCoeff
    exact Finset.measurable_fun_sum _ fun u _ => (Finset.measurable_fun_prod _
      fun j _ => (mean_tame β (u j)).1.div_const _).mul_const _
  · rw [← scalar_tensor]
    simpa only [sq,tensorSource,tensorForm] using tensor_mgf (n:=n) (k:=k) (multiCoeff (fun _ i => timeMean β i p))

-- REPORTS
end SK
end
end
#check SK.tensor_dot
#print axioms SK.tensor_dot
#check SK.scalar_tensor
#print axioms SK.scalar_tensor
#check SK.tensor_mgf
#print axioms SK.tensor_mgf
#check SK.scalar_tensor_mgf
#print axioms SK.scalar_tensor_mgf
