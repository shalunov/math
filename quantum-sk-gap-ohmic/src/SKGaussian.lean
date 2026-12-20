module
public import GibbsWard
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

abbrev Bond (n : ℕ) := Fin n × Fin n
abbrev Sample (n : ℕ) := Bond n → ℝ
def disorder (n : ℕ) : Measure (Sample n) :=
  Measure.pi fun _ => gaussianReal 0 1
instance (n : ℕ) : IsProbabilityMeasure (disorder n) := by unfold disorder; infer_instance
variable {n : ℕ}

theorem independent (n : ℕ) : iIndepFun (fun p : Bond n => fun g : Sample n => g p)
    (disorder n) :=
  iIndepFun_pi (μ := fun _ : Bond n => gaussianReal 0 1)
    (X := fun _ => fun x : ℝ => x) (fun _ => aemeasurable_id)

theorem standard (p : Bond n) :
    (disorder n).map (fun g => g p) = gaussianReal 0 1 :=
  (measurePreserving_eval (fun _ => gaussianReal 0 1) p).map_eq

def s (x : Cube n) (i : Fin n) : ℝ := if x i then -1 else 1
def bond (x : Cube n) (p : Bond n) := s x p.1 * s x p.2
def energy (g : Sample n) (x : Cube n) :=
  -(Real.sqrt (2*n))⁻¹ * ∑ p, g p * bond x p
def H (g : Sample n) (Γ : ℝ) := ham (energy g) Γ
def state (g : Sample n) (Γ β : ℝ) := rho (energy g) Γ β
def response (g : Sample n) (Γ β : ℝ) := folded (energy g) Γ β Z

theorem sign_eq (x : Cube n) (i : Fin n) : (s x i : ℂ) = Micro.sign i x := by
  cases h : x i <;> simp [Micro.sign,s,h]

theorem hamiltonian (g : Sample n) (Γ : ℝ) :
    H g Γ = (-((Real.sqrt (2*n) : ℝ) : ℂ)⁻¹) •
      (∑ p : Bond n, (g p : ℂ) • (Z p.1 * Z p.2)) - (Γ : ℂ) • ∑ i : Fin n, X i := by
  unfold H ham K
  congr 1
  ext x y
  by_cases h : x = y
  · subst y
    simp [D,Z,energy,bond,Matrix.sum_apply,sign_eq]
  · simp [D,Z,Matrix.sum_apply,h]

theorem finite_response (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β : ℝ) :
    LocalResponse (energy g) Γ β := micro_ward_kms _ _ _ hn hΓ

theorem folded_control (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β : ℝ) :
    Matrix.trace (state g Γ β) = 1 ∧ IsProbabilityMeasure (response g Γ β) ∧
    (response g Γ β) (Set.Iio 0) = 0 ∧
    (∀ w : ℂ, C (energy g) Γ β w = ∫ x, kms β w x ∂response g Γ β) ∧
    (∫ x, x^2 ∂response g Γ β) = 4*Γ^2 ∧
    ∀ Ω : ℝ, 0 < Ω → (response g Γ β).real {x : ℝ | Ω ≤ |x|} ≤ 4*Γ^2 / Ω^2 := by
  have e := finite_response hn g hΓ β
  exact ⟨e.unitTrace,e.foldedProb.1,e.nonnegative _,e.transform,e.second,e.tail⟩

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
def linear (a g : Sample n) := ∑ p, a p * g p

theorem laplace (a : Sample n) :
    (∫ g, Real.exp (linear a g) ∂disorder n) =
      Real.exp ((∑ p, a p ^ 2) / 2) := by
  have h (p : Bond n) :
      (∫ z : ℝ, Real.exp (a p * z) ∂gaussianReal 0 1) = Real.exp (a p ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a p)
  simp only [linear, disorder, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun p (z : ℝ) => Real.exp (a p * z)), Finset.sum_div,
    Real.exp_sum]
  exact prod_congr rfl fun p _ => h p

def fieldCoeff (β : ℝ) (x : Cube n) (p : Bond n) :=
  β / Real.sqrt (2*n) * bond x p

theorem exponent (β : ℝ) (g : Sample n) (x : Cube n) :
    -β * energy g x = linear (fieldCoeff β x) g := by
  unfold linear fieldCoeff energy
  rw [← mul_assoc, mul_sum]
  exact sum_congr rfl fun p _ => by ring

def overlap (x y : Cube n) := (∑ i, s x i * s y i) / n

theorem contraction (hn : 0 < n) (β : ℝ) (x y : Cube n) :
    (∑ p, fieldCoeff β x p * fieldCoeff β y p) =
      n * (β^2 / 2) * overlap x y ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (∑ p, fieldCoeff β x p * fieldCoeff β y p) =
      (β / Real.sqrt (2*n))^2 * (∑ i, s x i * s y i)^2 := by
    rw [Fintype.sum_prod_type, sq (∑ i, s x i * s y i), sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp only [fieldCoeff, bond];ring
  rw [he,div_pow,Real.sq_sqrt (by positivity)]
  unfold overlap
  field_simp


end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

theorem ltwo (p : Bond n) : MemLp (fun g : Sample n => g p) 2 (disorder n) := by
  have h : MemLp id 2 (gaussianReal 0 1) := by simpa using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact h.comp_measurePreserving (measurePreserving_eval _ p)

theorem mean_zero (p : Bond n) : (∫ g, g p ∂disorder n) = 0 := by
  rw [← integral_id_gaussianReal (v := 1) (μ := (0 : ℝ)),← standard p,
    integral_map (φ := fun g : Sample n => g p) (μ := disorder n) (f := fun x : ℝ => x) (measurable_pi_apply p).aemeasurable aestronglyMeasurable_id]

theorem orthogonal (p q : Bond n) :
    (∫ g, g p * g q ∂disorder n) = if p = q then 1 else 0 := by
  by_cases hp : p = q
  · subst q
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at h
    rw [← standard p, integral_map (φ := fun g : Sample n => g p) (μ := disorder n) (f := fun x : ℝ => x^2) (measurable_pi_apply p).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable] at h
    simpa only [if_true, sq] using h
  · have h := ((independent n).indepFun hp).integral_mul_eq_mul_integral
      (ltwo p).aestronglyMeasurable (ltwo q).aestronglyMeasurable
    simpa only [Pi.mul_apply,mean_zero,zero_mul,if_neg hp] using h

theorem linear_cov (a b : Sample n) :
    (∫ g, linear a g * linear b g ∂disorder n) = ∑ p, a p * b p := by
  have hi (p q : Bond n) :
      Integrable (fun g => (a p * b q) * (g p * g q)) (disorder n) :=
    ((ltwo p).integrable_mul (ltwo q)).const_mul _
  simp only [linear, sum_mul_sum,
    show ∀ a b x y : ℝ, a*x*(b*y) = a*b*(x*y) from fun _ _ _ _ => by ring]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  simp [integral_const_mul,orthogonal]

end SK
end
end

#check SK.independent
#print axioms SK.independent
#check SK.standard
#print axioms SK.standard
#check SK.sign_eq
#print axioms SK.sign_eq
#check SK.hamiltonian
#print axioms SK.hamiltonian
#check SK.finite_response
#print axioms SK.finite_response
#check SK.folded_control
#print axioms SK.folded_control
#check SK.laplace
#print axioms SK.laplace
#check SK.exponent
#print axioms SK.exponent
#check SK.contraction
#print axioms SK.contraction
#check SK.ltwo
#print axioms SK.ltwo
#check SK.mean_zero
#print axioms SK.mean_zero
#check SK.orthogonal
#print axioms SK.orthogonal
#check SK.linear_cov
#print axioms SK.linear_cov
