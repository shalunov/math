module
public import SKProduct
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
/-- Unnormalized two-state propagator, equal to exp(r) times the telegraph transition. -/
def pair (a t : ℝ) (x y : Bool) :=
  (Real.exp (t*a) + (if x = y then 1 else -1) * Real.exp (t*(-a))) / 2

theorem pair_zero (a : ℝ) (x y : Bool) : pair a 0 x y = if x = y then 1 else 0 := by
  by_cases h : x = y <;> norm_num [pair,h]

theorem pair_deriv (a : ℝ) (x y : Bool) : HasDerivAt (fun t => pair a t x y)
    (if (!x) = y then a else 0) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const a).exp).add
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (-a)).exp).const_mul
      (if x = y then (1 : ℝ) else -1))).div_const 2
  unfold pair
  convert h using 1 <;> try rfl
  cases x <;> cases y <;> norm_num

def free (a t : ℝ) (x y : Cube n) (S : Finset (Fin n)) :=
  ∏ i ∈ S, pair a t (x i) (y i)

theorem free_zero (a : ℝ) (x y : Cube n) (S : Finset (Fin n)) :
    free a 0 x y S = if ∀ i ∈ S, x i = y i then 1 else 0 := by
  simp only [free,pair_zero,prod_boole]
  split_ifs <;> simp_all

theorem free_deriv (a : ℝ) (x y : Cube n) (S : Finset (Fin n)) :
    HasDerivAt (fun t => free a t x y S)
      (∑ i ∈ S, a * free a 0 (flip i x) y S) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa [free] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert j S hj ih =>
    have hp := (pair_deriv a (x j) (y j)).mul ih
    have h1 : free a 0 (flip j x) y S = free a 0 x y S := by
      apply prod_congr rfl
      intro i hi
      simp [Micro.flip,ne_of_mem_of_not_mem hi hj]
    have h2 (z : Cube n) (t : ℝ) :
        free a t z y (insert j S) = pair a t (z j) (y j) * free a t z y S :=
      prod_insert hj
    simp_rw [h2]
    rw [sum_insert hj,h1]
    convert hp using 1 <;> try rfl
    rw [mul_sum]
    congr 1
    · simp only [Micro.flip, ↓reduceIte,pair_zero]
      split <;> ring
    · apply sum_congr rfl
      intro i hi
      simp only [Micro.flip, (ne_of_mem_of_not_mem hi hj).symm, ↓reduceIte]
      ring

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open scoped Matrix.Norms.Operator
variable {n : ℕ}
def step (g : Sample n) (Γ β t : ℝ) : Mat (Cube n) :=
  Matrix.of fun x y => ((Real.exp (t * (-β * energy g x)) *
    free (β*Γ) t x y univ : ℝ) : ℂ)

theorem full_zero (a : ℝ) (x y : Cube n) :
    free a 0 x y univ = if x = y then 1 else 0 := by
  rw [free_zero]
  simp [funext_iff]

theorem init (g : Sample n) (Γ β : ℝ) : step g Γ β 0 = 1 := by
  ext x y
  simp [step,full_zero,Matrix.one_apply,apply_ite]

theorem entry_deriv (g : Sample n) (Γ β : ℝ) (x y : Cube n) :
    HasDerivAt (fun t => step g Γ β t x y)
      (((-(β : ℂ)) • H g Γ) x y) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (-β * energy g x)).exp).mul
    (free_deriv (β*Γ) x y univ)).ofReal_comp
  convert h using 1 <;> try rfl
  simp only [H,ham,D,K,X,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.sum_apply,Matrix.diagonal_apply,Matrix.of_apply,
    full_zero,zero_mul,Real.exp_zero,one_mul, Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,Complex.ofReal_one,
    mul_sum]
  split <;> ring_nf <;> simp [mul_sum]

theorem matrixLimit {I : Type} {f : ℝ → Mat I} {b : Mat I} {l : Filter ℝ}
    (h : ∀ i j, Tendsto (fun t => f t i j) l (𝓝 (b i j))) :
    Tendsto f l (𝓝 b) := by
  change Tendsto (fun t i j => f t i j) l (𝓝 (fun i j => b i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

theorem mat_deriv {I : Type} [Fintype I] {F : ℝ → Mat I} {B : Mat I}
    (h : ∀ x y, HasDerivAt (fun t => F t x y) (B x y) 0) : HasDerivAt F B 0 :=
  (hasDerivAt_iff_tendsto_slope_zero (f := F) (f' := B) (x := (0:ℝ))).mpr
    (matrixLimit (f := fun t : ℝ => t⁻¹ • (F (0 + t) - F 0)) (b := B) fun x y => by
      simp only [Matrix.smul_apply, Matrix.sub_apply]
      have hh := hasDerivAt_iff_tendsto_slope_zero.mp (h x y)
      exact hh)

theorem generator (g : Sample n) (Γ β : ℝ) :
    HasDerivAt (step g Γ β) ((-(β : ℂ)) • H g Γ) 0 :=
  mat_deriv (entry_deriv g Γ β)

def slices (g : Sample n) (Γ β : ℝ) (k : ℕ) := step g Γ β (k : ℝ)⁻¹ ^ k

set_option maxHeartbeats 800000 in
theorem trotter (g : Sample n) (Γ β : ℝ) :
    Tendsto (slices g Γ β) atTop (𝓝 (energyExp (H g Γ) (-(β : ℂ)))) :=
  product_formula (init g Γ β) (generator g Γ β)

end SK
end
end

#check SK.pair_zero
#print axioms SK.pair_zero
#check SK.pair_deriv
#print axioms SK.pair_deriv
#check SK.free_zero
#print axioms SK.free_zero
#check SK.free_deriv
#print axioms SK.free_deriv
#check SK.full_zero
#print axioms SK.full_zero
#check SK.init
#print axioms SK.init
#check SK.entry_deriv
#print axioms SK.entry_deriv
#check SK.matrixLimit
#print axioms SK.matrixLimit
#check SK.mat_deriv
#print axioms SK.mat_deriv
#check SK.generator
#print axioms SK.generator
#check SK.trotter
#print axioms SK.trotter
