module
public import SKFour

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Complex
def thermalF (d : Cube n → ℝ) (Γ β h a : ℝ) (z : ℂ) :=
  (∑ i, ∑ j, placed d Γ β h a i j z) / (n:ℂ)^2

def thermalD (d : Cube n → ℝ) (Γ β h a : ℝ) (z : ℂ) :=
  (thermalF d Γ β h a z - thermalF d Γ β 0 a z)/2

def displacement (d : Cube n → ℝ) (Γ β h a : ℝ) :=
  ∫ p, (sampleY p h a - sampleY p 0 a)^2 ∂gibbsLoops d Γ β

theorem spin_m (i : Fin n) (a : ℝ) : Measurable (fun p : History n => spin p i a) :=
  (measurable_of_finite (fun z : Cube n => SK.s z i)).comp
    ((measurable_pi_apply a).comp spin_meas)

theorem abs_spin (p : History n) (i : Fin n) (a : ℝ) : |spin p i a| = 1 := by
  unfold spin SK.s
  split <;> norm_num

theorem lag_prod_int (μ : Measure (History n)) [IsFiniteMeasure μ] (u v a : ℝ) (i j : Fin n) :
    Integrable (fun p => localLag p i u a * localLag p j v a) μ := by
  have h (l : Fin n) (t : ℝ) : Measurable (fun p => localLag p l t a) :=
    (spin_m l t).mul (spin_m l _)
  refine (integrable_const (1:ℝ)).mono' ((h i u).mul (h j v)).aestronglyMeasurable ?_
  filter_upwards with p
  simp [Real.norm_eq_abs,localLag,abs_spin]

theorem sample_prod (p : History n) (u v a : ℝ) :
    sampleY p u a * sampleY p v a =
      (∑ i, ∑ j, localLag p i u a * localLag p j v a) / n^2 := by
  rw [sampleY,sampleY,div_mul_div_comm,Finset.sum_mul_sum,← sq]

theorem prod_int (μ : Measure (History n)) [IsFiniteMeasure μ] (u v a : ℝ) :
    Integrable (fun p => sampleY p u a * sampleY p v a) μ := by
  simp_rw [sample_prod]
  exact (integrable_finsetSum univ fun i _ => integrable_finsetSum univ
    fun j _ => lag_prod_int μ u v a i j).div_const _

theorem sum_products (μ : Measure (History n)) [IsFiniteMeasure μ] (u v a : ℝ) :
    ((∫ p, sampleY p u a * sampleY p v a ∂μ : ℝ) : ℂ) =
    (∑ i, ∑ j, ∫ p, ((localLag p i u a * localLag p j v a : ℝ) : ℂ) ∂μ)/(n:ℂ)^2 := by
  simp_rw [sample_prod]
  rw [integral_div,integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun j _ => lag_prod_int μ u v a i j)]
  simp_rw [integral_finsetSum _ (fun j _ => lag_prod_int μ u v a _ j),
    integral_complex_ofReal,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_natCast]

variable (d : Cube n → ℝ) {Γ β h a : ℝ} (hg : 0 ≤ Γ) (hh : 0 ≤ h)
  (ha : 0 ≤ a) (he : h+a ≤ β)
include hg hh ha he

theorem placed_mean :
    ((∫ p, sampleY p 0 a * sampleY p h a ∂gibbsLoops d Γ β : ℝ) : ℂ) =
      thermalF d Γ β h a I := by
  have := gibbs_probability d hg (by linarith : 0 ≤ β)
  rw [sum_products]
  simp_rw [four_marks d hg hh ha he]
  rfl

theorem second_rotation :
    ((∫ p, sampleY p h a * sampleY p h a ∂gibbsLoops d Γ β : ℝ) : ℂ) =
      thermalF d Γ β 0 a I := by
  have := gibbs_probability d hg (by linarith : 0 ≤ β)
  rw [← placed_mean d hg (le_refl 0) ha (by linarith : 0+a ≤ β),
    sum_products,sum_products]
  simp_rw [shifted_square d hg hh ha he]

theorem same_path_defect :
    (displacement d Γ β h a : ℂ) = -4 * thermalD d Γ β h a I := by
  have := gibbs_probability d hg (by linarith : 0 ≤ β)
  have A := prod_int (gibbsLoops d Γ β) h h a
  have B := prod_int (gibbsLoops d Γ β) 0 0 a
  have C := (prod_int (gibbsLoops d Γ β) 0 h a).const_mul 2
  have r (p : History n) : (sampleY p h a - sampleY p 0 a)^2 =
      sampleY p h a * sampleY p h a + sampleY p 0 a * sampleY p 0 a -
      2*(sampleY p 0 a * sampleY p h a) := by ring
  unfold displacement thermalD
  simp_rw [r]
  rw [integral_sub (f := fun p => sampleY p h a * sampleY p h a + sampleY p 0 a * sampleY p 0 a) (A.add B) C, integral_add A B, integral_const_mul,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    second_rotation d hg hh ha he,placed_mean d hg hh ha he,
    placed_mean d hg (le_refl 0) ha (by linarith : 0+a ≤ β)]
  push_cast
  ring

-- REPORTS
end SK
end
end
#check SK.spin_m
#print axioms SK.spin_m
#check SK.abs_spin
#print axioms SK.abs_spin
#check SK.lag_prod_int
#print axioms SK.lag_prod_int
#check SK.sample_prod
#print axioms SK.sample_prod
#check SK.prod_int
#print axioms SK.prod_int
#check SK.sum_products
#print axioms SK.sum_products
#check SK.placed_mean
#print axioms SK.placed_mean
#check SK.second_rotation
#print axioms SK.second_rotation
#check SK.same_path_defect
#print axioms SK.same_path_defect
