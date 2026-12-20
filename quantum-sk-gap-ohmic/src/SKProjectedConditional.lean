module
public import SKRowMoments
public import SKReplicaTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical NNReal
namespace SK
namespace ProjectedOverlap

variable {ι P : Type} [Fintype ι] {n : ℕ}

def column (x : Fin n→ι→ℝ) (g : (ι×ι)→ℝ) (i : Fin n) (v : ι) :=
  ∑ u, x i u*g (u,v)

def gramSquare (x : Fin n→ι→ℝ) (φ : P→ι→ℝ) (y : Fin n→P) :=
  ∑ j : ι×ι,(∑ i,x i j.1*φ (y i) j.2)^2

def mixedExponent (κ : ℝ) (x : Fin n→ι→ℝ) (φ : P→ι→ℝ)
    (g : (ι×ι)→ℝ) (y : Fin n→P) :=
  ∑ i, ∑ v,(κ*column x g i v)*φ (y i) v

private theorem mixed_commute (κ : ℝ) (x : Fin n→ι→ℝ) (φ : P→ι→ℝ)
    (g : (ι×ι)→ℝ) (y : Fin n→P) :
    mixedExponent κ x φ g y =
      ∑ j : ι×ι, (κ*(∑ i,x i j.1*φ (y i) j.2))*g j := by
  unfold mixedExponent column
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i,∑ u,∑ v, (κ*(x i u*g (u,v)))*φ (y i) v :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ u,∑ i,∑ v, (κ*(x i u*g (u,v)))*φ (y i) v := Finset.sum_comm
    _ = ∑ u,∑ v,∑ i, (κ*(x i u*g (u,v)))*φ (y i) v :=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _ = _ := by
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _=>?_))
      exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem whiteQuadratic_one_int {θ : ℝ} (hθ : θ<1) :
    Integrable (fun x : ℝ=>Real.exp (θ*x^2/2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Eventually.of_forall (fun _=>gaussianPDF_lt_top))]
  simp only [toReal_gaussianPDF,smul_eq_mul]
  have h (y : ℝ) : gaussianPDFReal 0 1 y*Real.exp (θ*y^2/2) =
      (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-((1-θ)/2)*y^2) := by
    simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one]
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  exact (integrable_exp_neg_mul_sq (by linarith : 0<(1-θ)/2)).const_mul _

/-- The auxiliary k² standard-Gaussian quadratic moment is finite
when the dimension-free coefficient is strictly below one. -/
theorem whiteQuadratic_int {θ : ℝ} (hθ : θ<1) :
    Integrable (fun g : (ι×ι)→ℝ=>Real.exp (θ/2*(∑ j,g j^2))) (white (ι×ι)) := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  unfold white
  have hi : Integrable (fun x : ℝ=>Real.exp ((θ/2)*x^2)) (gaussianReal 0 1) := by
    convert whiteQuadratic_one_int hθ using 1
    funext u
    congr 1
    ring
  exact Integrable.fintype_prod (μ:=fun _ : ι×ι=>gaussianReal 0 1) (fun _=>hi)

private theorem gram_columns (x : Fin n→ι→ℝ) {D : ℝ}
    (hx : ∀ w : ι→ℝ,(∑ i,(∑ u,x i u*w u)^2)≤(n:ℝ)*D*(∑ u,(w u)^2))
    (g : (ι×ι)→ℝ) :
    (∑ i,∑ v,(column x g i v)^2)≤(n:ℝ)*D*(∑ j : ι×ι,(g j)^2) := by
  calc
    _ = ∑ v,∑ i,(column x g i v)^2 := Finset.sum_comm
    _ ≤ ∑ v,(n:ℝ)*D*(∑ u,g (u,v)^2) :=
      Finset.sum_le_sum (fun v _=>hx (fun u=>g (u,v)))
    _ = _ := by
      rw [← Finset.mul_sum,Fintype.sum_prod_type]
      congr 1
      exact Finset.sum_comm

/-- Exact conditional second-copy moment on finitely many projected
clock coordinates. The first copy is fixed and its *empirical* Gram
cap is the premise. The bound is independent of n whenever
κ=β/√n and β² d D<1. -/
theorem finite_projected_conditional [MeasurableSpace P] (ν : Measure P) [IsProbabilityMeasure ν]
    (φ : P→ι→ℝ) (hφ : Measurable φ) (hc : ∀ y v,|φ y v|≤1)
    (x : Fin n→ι→ℝ) {κ d D : ℝ} (hd : 0≤d)
    (hs : ∀ w : ι→ℝ,
      (∫ y, Real.exp (∑ v,w v*φ y v) ∂ν)≤Real.exp (d/2*(∑ v,(w v)^2)))
    (hx : ∀ w : ι→ℝ,(∑ i,(∑ u,x i u*w u)^2)≤(n:ℝ)*D*(∑ u,(w u)^2))
    (hθ : κ^2*d*(n:ℝ)*D<1) :
    (∫ y,Real.exp (κ^2/2*gramSquare x φ y) ∂iidPaths ν n) ≤
      ∫ g : (ι×ι)→ℝ,Real.exp ((κ^2*d*(n:ℝ)*D)/2*(∑ j,(g j)^2))
        ∂white (ι×ι) := by
  let μ := iidPaths ν n
  let Z := white (ι×ι)
  let U (p : ((ι×ι)→ℝ) × (Fin n→P)) :=
    Real.exp (mixedExponent κ x φ p.1 p.2)
  let c := κ^2*d*(n:ℝ)*D
  let M (g : (ι×ι)→ℝ) := Real.exp (c/2*(∑ j,(g j)^2))
  have fMeas (v : ι) : Measurable (fun y=>φ y v) := (measurable_pi_apply v).comp hφ
  have hM : Measurable U := by
    unfold U mixedExponent column
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro v _
    apply Measurable.mul _ ((fMeas v).comp ((measurable_pi_apply i).comp measurable_snd))
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun u _=>
      measurable_const.mul ((measurable_pi_apply (u,v)).comp measurable_fst))
  have hMInt : Integrable M Z := whiteQuadratic_int hθ
  have hY (g : (ι×ι)→ℝ) :
      Integrable (fun y=>U (g,y)) μ ∧ (∫ y,U (g,y) ∂μ)≤M g := by
    let w (i : Fin n) (v : ι) := κ*column x g i v
    have hi (i : Fin n) : Integrable (fun y=>Real.exp (∑ v,w i v*φ y v)) ν := by
      apply Integrable.of_bound
        ((Finset.measurable_fun_sum _ (fun v _=>measurable_const.mul (fMeas v))).exp).aestronglyMeasurable
        (Real.exp (∑ v,|w i v|))
      filter_upwards with y
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      refine Finset.sum_le_sum (fun v _=>?_ )
      exact (le_abs_self _).trans (calc
        |w i v*φ y v| = |w i v| * |φ y v| := abs_mul _ _
        _ ≤ |w i v| := mul_le_of_le_one_right (abs_nonneg _) (hc y v))
    have he (y : Fin n→P) : U (g,y)=∏ i,Real.exp (∑ v,w i v*φ (y i) v) := by
      unfold U w mixedExponent
      rw [Real.exp_sum]
    simp_rw [he]
    constructor
    · exact Integrable.fintype_prod hi
    · change (∫ y : Fin n→P, (∏ i,Real.exp (∑ v,w i v*φ (y i) v))
          ∂Measure.pi (fun _ : Fin n=>ν)) ≤ M g
      rw [integral_fintype_prod_eq_prod (fun i y=>Real.exp (∑ v,w i v*φ y v))]
      refine (Finset.prod_le_prod₀ (fun i _=>integral_nonneg (fun _=>(Real.exp_pos _).le))
        (fun i _=>hs (w i))).trans ?_
      rw [← Real.exp_sum]
      unfold M c
      apply Real.exp_le_exp.mpr
      have hw : (∑ i, d/2*(∑ v,(w i v)^2)) =
          (κ^2*d/2)*(∑ i,∑ v,(column x g i v)^2) := by
        simp_rw [w,mul_pow,← Finset.mul_sum]
        ring
      rw [hw]
      have h := mul_le_mul_of_nonneg_left (gram_columns x hx g)
        (show 0≤κ^2*d/2 from div_nonneg (mul_nonneg (sq_nonneg κ) hd) (by norm_num))
      exact h.trans_eq (by ring)
  have hI : Integrable U (Z.prod μ) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun g=>(hY g).1),?_⟩
    apply hMInt.mono' hM.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with g
    have he (y : Fin n→P) : ‖U (g,y)‖=U (g,y) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [he]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>(Real.exp_pos _).le))]
    exact (hY g).2
  have hG (y : Fin n→P) :
      (∫ g,U (g,y) ∂Z)=Real.exp (κ^2/2*gramSquare x φ y) := by
    unfold U
    simp_rw [mixed_commute]
    have hh := white_laplace (ι:=ι×ι) (fun j=>κ*(∑ i,x i j.1*φ (y i) j.2)) 0
    simp only [add_zero,mul_pow,← Finset.mul_sum] at hh
    rw [hh]
    unfold gramSquare
    congr 1
    ring
  change (∫ y,Real.exp (κ^2/2*gramSquare x φ y) ∂μ)≤∫ g,M g ∂Z
  simp_rw [← hG]
  rw [← integral_prod_symm U hI,integral_prod U hI]
  exact integral_mono hI.integral_prod_left hMInt (fun g=>(hY g).2)

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.whiteQuadratic_one_int
#print axioms SK.ProjectedOverlap.whiteQuadratic_int
#print axioms SK.ProjectedOverlap.finite_projected_conditional

