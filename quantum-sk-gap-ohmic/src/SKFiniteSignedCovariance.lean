module
public import SKFinitePositiveRay
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory Finset Set ProbabilityTheory Filter
open scoped Classical
namespace SK
namespace ProjectedOverlap

variable {P I : Type} [MeasurableSpace P] [MeasurableSingletonClass P] [Fintype P] [Fintype I]

def finiteTiltMean (p X : P→ℝ) (t : ℝ) (f : P→ℝ) :=
  (∑ x,p x*f x*Real.exp (t*X x))/rayMoment p X 0 t

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem finiteTiltMean_sum {J : Type} [Fintype J] (p X : P→ℝ) (t : ℝ) (L : J→P→ℝ) :
    finiteTiltMean p X t (fun x=>∑ j,L j x) = ∑ j,finiteTiltMean p X t (L j) := by
  unfold finiteTiltMean
  rw [← Finset.sum_div]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
private theorem finiteTiltMean_mul (p X : P→ℝ) (t c : ℝ) (f : P→ℝ) :
    finiteTiltMean p X t (fun x=>c*f x) = c*finiteTiltMean p X t f := by
  unfold finiteTiltMean
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _=>by ring)

omit [MeasurableSpace P] [MeasurableSingletonClass P] in
theorem finiteTilt_variance_expansion (p : P→ℝ) (σ : P→I→ℝ) (w : I→ℝ) (t : ℝ) :
    let X (x : P) := ∑ j,w j*σ x j;
    rayMoment p X 2 t/rayMoment p X 0 t-(rayMoment p X 1 t/rayMoment p X 0 t)^2 =
      ∑ ij : I×I,w ij.1*w ij.2 *
        (finiteTiltMean p X t (fun x=>σ x ij.1*σ x ij.2) -
          finiteTiltMean p X t (fun x=>σ x ij.1)*finiteTiltMean p X t (fun x=>σ x ij.2)) := by
  dsimp only
  let X (x : P) := ∑ j,w j*σ x j
  have e : (fun x=>(X x)^2) = fun x=>∑ ij : I×I,(w ij.1*w ij.2)*(σ x ij.1*σ x ij.2) := by
    funext x
    unfold X
    rw [pow_two,Finset.sum_mul,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))
  have h₁ : rayMoment p X 1 t/rayMoment p X 0 t = ∑ j,w j*finiteTiltMean p X t (fun x=>σ x j) := by
    calc
      _ = finiteTiltMean p X t X := by simp [finiteTiltMean,rayMoment]
      _ = _ := by unfold X;rw [finiteTiltMean_sum]; simp_rw [finiteTiltMean_mul]
  have h₂ : rayMoment p X 2 t/rayMoment p X 0 t =
      ∑ ij : I×I,(w ij.1*w ij.2)*finiteTiltMean p X t (fun x=>σ x ij.1*σ x ij.2) := by
    change finiteTiltMean p X t (fun x=>(X x)^2)=_
    rw [e,finiteTiltMean_sum]
    simp_rw [finiteTiltMean_mul]
  change rayMoment p X 2 t/rayMoment p X 0 t-(rayMoment p X 1 t/rayMoment p X 0 t)^2 = _
  rw [h₁,h₂,pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _=>by ring)

/-- Exact finite signed quadratic MGF once the normalized positive
field correlations are dominated entrywise by C along the positive
ray. This is the contract needed from the same-interaction ghost
current comparison. It requires sitewise nonnegative fields. -/
theorem finite_Ising_signed_of_cov_dom (ν : Measure P) [IsProbabilityMeasure ν]
    (σ : P→I→ℝ) (hσ : Measurable σ) (hspin : ∀ p j,σ p j=1 ∨ σ p j= -1)
    (hGKS : ∀ A : Finset I,0≤∫ p,∏ j∈A,σ p j ∂ν)
    (hzero : ∀ j, (∫ x,σ x j ∂ν)=0)
    (w : I→ℝ) (C : I×I→ℝ) {v : ℝ}
    (hC : (∑ ij,|w ij.1| * |w ij.2| * C ij)≤v)
    (hcov : let p (x : P) := ν.real {x};
      let X (x : P) := ∑ j,|w j| * σ x j;
      ∀ t∈Icc (0:ℝ) 1, ∀ ij : I×I,
        finiteTiltMean p X t (fun x=>σ x ij.1*σ x ij.2) -
          finiteTiltMean p X t (fun x=>σ x ij.1)*finiteTiltMean p X t (fun x=>σ x ij.2) ≤ C ij) :
    (∫ p,Real.exp (∑ j,w j*σ p j) ∂ν)≤Real.exp (v/2) := by
  refine (finite_Ising_abs_field ν σ hσ hspin hGKS w).trans ?_
  let p (x : P) := ν.real {x}
  let X (x : P) := ∑ j,|w j| * σ x j
  have hi (f : P→ℝ) : Integrable f ν := Integrable.of_finite
  have hm (f : P→ℝ) : (∫ x,f x ∂ν)=∑ x,p x*f x := by
    simpa only [smul_eq_mul,p] using integral_fintype (hi f)
  have hp (x : P) : 0≤p x := measureReal_nonneg
  have hn : ∑ x,p x = 1 := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using (hm (fun _=>1)).symm
  have hzeroX : ∑ x,p x*X x = 0 := by
    rw [← hm]
    unfold X
    rw [integral_finsetSum _ (fun j _=>hi _)]
    simp_rw [integral_const_mul,hzero,mul_zero,Finset.sum_const_zero]
  rw [show (fun x=>Real.exp (∑ j,|w j| * σ x j)) = fun x=>Real.exp (X x) from rfl,hm]
  refine finite_ray_MGF p X hp hn hzeroX (fun t ht=>?_ )
  have e := finiteTilt_variance_expansion p σ (fun j=>|w j|) t
  dsimp only at e
  change _ = _ at e
  rw [e]
  exact (Finset.sum_le_sum (fun ij _=>mul_le_mul_of_nonneg_left (hcov t ht ij) (by positivity))).trans hC

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.finiteTilt_variance_expansion
#print axioms SK.ProjectedOverlap.finite_Ising_signed_of_cov_dom
