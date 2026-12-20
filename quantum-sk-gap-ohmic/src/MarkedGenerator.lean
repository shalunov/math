module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MarkedEuler


/-! WhiteIBP -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Real Finset Matrix
variable {n : ℕ}

theorem first_white (f : Field n → ℝ) :
    (∫ z, f z.1 ∂pairLaw n) = ∫ z, white z * f z := by
  have := gaussian_prob n
  simpa [gaussian_eval f] using pair_indep f (fun _ => 1)

theorem first_int {f : Field n → ℝ} (h : Integrable (fun z => f z.1) (pairLaw n)) :
    Integrable (fun z => white z * f z) := by
  rw [pair_int, Measure.volume_eq_prod] at h
  apply h.integral_prod_left.congr
  filter_upwards with x
  simp only [pairDensity,mul_assoc,integral_const_mul,integral_mul_const,(white_normal n).2,one_mul]

theorem white_ibp (f : Jet n) (i : Fin (n+1)) :
    Integrable (fun z => white z * (f.f z * z i)) ∧
    (∫ z, white z * (f.f z * z i)) = ∫ z, white z * f.grad z i := by
  have := pair_prob n
  let F (t : ℝ) (z : Pair n) := f.f (z + move 0 t i).1
  let D (t : ℝ) (z : Pair n) := f.grad (z + move 0 t i).1 i
  have m (t) : Measurable (F t) := f.meas.comp (step_meas _ _ _)
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=pairLaw n) (F:=F) (F':=D)
    (s:=Set.univ) (x₀:=(0:ℝ)) univ_mem
    (Eventually.of_forall fun t => (m t).aestronglyMeasurable)
    ((integrable_const f.C).mono' (m 0).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (f.bound _)))
    (((f.dm i).comp (step_meas 0 0 i))).aestronglyMeasurable
    (ae_of_all _ (fun z t _ => (Real.norm_eq_abs _).le.trans (f.dbound _ i))) (integrable_const f.C)
    (ae_of_all _ (fun z t _ => by simpa [D,F] using jet_move f z 0 t i))
  have q := tilt_derivative 0 i (f:=fun z => f.f z.1)
    (f.meas.comp measurable_fst) (C:=f.C) (fun z => f.bound _)
  have t := q.2.unique r.2
  refine ⟨first_int (by simpa [speed] using q.1),?_⟩
  rw [← first_white (fun z => f.f z * z i), ← first_white (fun z => f.grad z i)]
  simpa [D,move,speed] using t

def offset (f : Jet n) (s : Field n) : Jet n where
  f z := f.f (z+s)
  grad z := f.grad (z+s)
  C := f.C
  pos := f.pos
  bound _ := f.bound _
  dbound _ := f.dbound _
  meas := f.meas.comp (measurable_id.add measurable_const)
  dm i := (f.dm i).comp (measurable_id.add measurable_const)
  chain h := f.chain (h.add_const s)

theorem shifted_ibp (f : Jet n) (s : Field n) (i : Fin (n+1)) :
    Integrable (fun z => white (z-s) * (f.f z * (z i - s i))) ∧
    (∫ z, white (z-s) * (f.f z * (z i - s i))) = ∫ z, white (z-s) * f.grad z i := by
  obtain ⟨h,e⟩ := white_ibp (offset f s) i
  rw [← integral_sub_right_eq_self _ s,← integral_sub_right_eq_self
    (fun z => white z * (offset f s).grad z i) s] at e
  exact ⟨by simpa [offset] using h.comp_sub_right s,by simpa [offset] using e⟩

end Marked
end
end

/-! PosteriorIBP -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Real Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {x : Field n} {K : ℝ → ℝ}

theorem joint_translate (Γ h : ℝ) (d : 0 < δ) (sk : Spectral K) (x : Field n)
    (b : Spins n) (u : Field n) :
    joint Γ δ h (root x δ K) b u =
    weight Γ δ h K x b * white (u - source (root x δ K) δ b) := by
  let W := root x δ K
  let v := source W δ b
  have t : white (u-v) = white u * exp (∑ i, v i * u i) / exp (∑ i, v i ^2/2) := by
    rw [white,white,exp_sum,exp_sum,← prod_mul_distrib,← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [Pi.sub_apply,gauss,gauss,div_mul_eq_mul_div,← exp_add,div_right_comm,← exp_sub]
    ring_nf
  change joint Γ δ h W b u = weight Γ δ h K x b * white (u-v)
  rw [joint,field_tilt,t,← bath_tilt Γ h d x K W (factor x d sk) b]
  unfold v
  field_simp

def driftScore (Γ δ h : ℝ) (W : Sq n) (u : Field n) (i : Fin (n+1)) :=
  u i - Wᵀ.mulVec (force Γ δ h (fieldOf W u)) i

theorem force_mean (Γ δ h : ℝ) (W : Sq n) (u : Field n) (i : Fin (n+1)) :
    Wᵀ.mulVec (force Γ δ h (fieldOf W u)) i =
      ∑ b, law Γ δ h (fieldOf W u) b * source W δ b i := by
  simp only [mulVec,dotProduct,force,mean,av,source,eta,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem disintegrated_score (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x u : Field n) (i : Fin (n+1)) (v : ℝ) :
    density Γ δ h K x u * (v * driftScore Γ δ h (root x δ K) u i) =
    ∑ b, gibbs Γ δ h K x b * (white (u - source (root x δ K) δ b) *
      (v * (u i - source (root x δ K) δ b i))) := by
  let W := root x δ K
  have l : driftScore Γ δ h W u i =
      ∑ b, condLaw Γ δ h K x u b * (u i - source W δ b i) := by
    simp only [driftScore,force_mean,mul_sub,sum_sub_distrib,← Finset.sum_mul,cond_prob a d h]
    rw [one_mul]
    rfl
  rw [l,mul_left_comm, Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc (density Γ δ h K x u) _ _,condition a d h,joint_translate Γ h d sk]
  unfold gibbs W partition
  ring

theorem shifted_grad_int (f : Jet n) (s : Field n) (i : Fin (n+1)) :
    Integrable (fun u => white (u-s) * f.grad u i) := by
  refine (((white_normal n).1.comp_sub_right s).mul_const f.C).mono' ?_ ?_
  · have m : Measurable (white (n:=n)) := by unfold white gauss; fun_prop
    exact ((m.comp (measurable_id.sub measurable_const)).mul (f.dm i)).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (white_pos _)]
  exact mul_le_mul_of_nonneg_left (f.dbound _ i) (white_pos _).le

theorem disintegrated_grad (Γ h : ℝ) (d : 0 < δ) (sk : Spectral K)
    (x u : Field n) (v : ℝ) :
    density Γ δ h K x u * v =
      ∑ b, gibbs Γ δ h K x b * (white (u-source (root x δ K) δ b) * v) := by
  rw [density,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  rw [joint_translate Γ h d sk]
  unfold gibbs partition
  ring

end Marked
end
end

/-! ScoreLaw -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Real Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {x : Field n} {K : ℝ → ℝ}

theorem posterior_eval (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : Field n)
    (f : Field n → ℝ) :
    (∫ u, f u ∂noiseLaw Γ δ h K x) = ∫ u, density Γ δ h K x u * f u := by
  rw [noiseLaw,integral_withDensity_eq_integral_toReal_smul
    (density_meas Γ δ h K x).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos a d h K x _).le,smul_eq_mul]

theorem posterior_int (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (K : ℝ → ℝ) (x : Field n)
    (f : Field n → ℝ) :
    Integrable f (noiseLaw Γ δ h K x) ↔ Integrable (fun u => density Γ δ h K x u * f u) := by
  have b := integrable_withDensity_iff_integrable_coe_smul₀ (g:=f) (μ:=(volume : Measure (Field n)))
    (density_meas Γ δ h K x).real_toNNReal.aemeasurable
  simpa only [noiseLaw,Real.coe_toNNReal _ (density_pos a d h K x _).le,ENNReal.coe_nnreal_eq,
    smul_eq_mul] using b

/-- Integration by parts against the actual posterior, allowing a singular bath. -/
theorem posterior_ibp (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (f : Jet n) (i : Fin (n+1)) :
    Integrable (fun u => f.f u * driftScore Γ δ h (root x δ K) u i) (noiseLaw Γ δ h K x) ∧
    Integrable (fun u => f.grad u i) (noiseLaw Γ δ h K x) ∧
    (∫ u, f.f u * driftScore Γ δ h (root x δ K) u i ∂noiseLaw Γ δ h K x) =
      ∫ u, f.grad u i ∂noiseLaw Γ δ h K x := by
  let s := source (root x δ K) δ
  have l (b) := ((shifted_ibp f (s b) i).1.const_mul (gibbs Γ δ h K x b))
  have r (b) := (shifted_grad_int f (s b) i).const_mul (gibbs Γ δ h K x b)
  rw [posterior_int a d,posterior_int a d,posterior_eval a d,posterior_eval a d]
  simp_rw [disintegrated_score a d h sk,disintegrated_grad Γ h d sk]
  refine ⟨integrable_finsetSum _ (fun b _ => l b),integrable_finsetSum _ (fun b _ => r b),?_⟩
  rw [integral_finsetSum _ (fun b _ => l b),integral_finsetSum _ (fun b _ => r b)]
  apply sum_congr rfl
  intro b _
  rw [integral_const_mul,integral_const_mul,(shifted_ibp f _ i).2]

theorem score_partial (a : 0 < Γ) (d : 0 < δ) (h : ℝ)
    (W : Sq n) (u : Field n) (i j : Fin (n+1)) :
    HasDerivAt (fun t => driftScore Γ δ h W (shift u j t) i)
      ((1 - Wᵀ * responseAt Γ δ h (fieldOf W u) * W : Sq n) i j) 0 := by
  have l : HasDerivAt (shift u j) (Pi.single j 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases e : k = j
    · subst k; simpa [shift] using (hasDerivAt_id' (0:ℝ)).const_add (u j)
    · simp [shift,e,hasDerivAt_const]
  have u0 : shift u j 0 = u := by ext; simp [shift]
  have q : HasDerivAt (fun t => fieldOf W (shift u j t)) (W.col j) 0 := by
    rw [← mulVec_single_one W j]
    exact hasDerivAt_pi.mpr (matrix_deriv W (hasDerivAt_pi.mp l))
  have r := matrix_deriv Wᵀ (v:=fun t => force Γ δ h (fieldOf W (shift u j t)))
    (w:=(responseAt Γ δ h (fieldOf W (shift u j 0))).mulVec (W.col j))
    (along_force a d h q) i
  rw [u0,mulVec_mulVec] at r
  have e := (hasDerivAt_pi.mp l i).sub r
  have k : (1 : Sq n) i j = (Pi.single j (1:ℝ) : Field n) i := by simp [Matrix.one_apply,Pi.single_apply]
  rw [Matrix.sub_apply,k]
  exact e

end Marked
end
end

/-! Coercive -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {x : Field n} {K : ℝ → ℝ}

theorem row_quadratic {A : Sq n} {b : ℝ} (p : nn A) (s : Aᵀ = A)
    (h : ∀ i, ∑ j, A i j ≤ b) (v : Field n) :
    dotProduct v (A.mulVec v) ≤ b * dotProduct v v := by
  have e : (∑ i, ∑ j, A i j * (v i)^2) ≤ b * dotProduct v v := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul,← sq]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have f : (∑ i, ∑ j, A i j * (v j)^2) ≤ b * dotProduct v v := by
    rw [sum_comm]
    have a (i j) : A i j = A j i := congrArg (fun M => M j i) s
    simpa only [a] using e
  have y : 2*dotProduct v (A.mulVec v) ≤
      (∑ i, ∑ j, A i j * (v i)^2) + (∑ i, ∑ j, A i j * (v j)^2) := by
    simp only [mulVec,dotProduct,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith only [mul_nonneg (p i j) (sq_nonneg (v i-v j))]
  linarith

theorem square_bound {W : Sq n} {b : ℝ}
    (h : ∀ u, dotProduct u ((W * Wᵀ).mulVec u) ≤ b * dotProduct u u)
    (v : Field n) : dotProduct (W.mulVec v) (W.mulVec v) ≤ b * dotProduct v v := by
  let u := W.mulVec v
  have l := h u
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at l
  have q := Finset.sum_mul_sq_le_sq_mul_sq univ (Wᵀ.mulVec u) v
  simp only [sq] at q
  have z : dotProduct (Wᵀ.mulVec u) v = dotProduct u u := by
    rw [mulVec_transpose,← dotProduct_mulVec]
  change dotProduct (Wᵀ.mulVec u) v * dotProduct (Wᵀ.mulVec u) v ≤
    dotProduct (Wᵀ.mulVec u) (Wᵀ.mulVec u) * dotProduct v v at q
  rw [z] at q
  have p (x : Field n) : 0 ≤ dotProduct x x := sum_nonneg fun i _ => mul_self_nonneg _
  rcases (p u).eq_or_lt with t|t
  · have e := h v
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at e
    exact t.ge.trans ((p _).trans e)
  have y := q.trans (mul_le_mul_of_nonneg_right l (p _))
  rw [mul_comm b,mul_assoc] at y
  exact le_of_mul_le_mul_left y t

theorem posterior_curvature (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ)
    (sk : Spectral K) (hi : Integrable K) (fine : eu Γ δ * bu K δ < 1)
    (u v : Field n) :
    let W := root x δ K
    let C := responseAt Γ δ h (fieldOf W u)
    (1-eu Γ δ*bu K δ)*dotProduct v v ≤ dotProduct v ((1-Wᵀ*C*W).mulVec v) := by
  intro W C
  have r := margin a d (bath_profile sk hi) m fine
  have b : nn (bathMatrix x δ K) := fun _ _ =>
    mul_nonneg d.le ((spectral_basic sk).2 _)
  have s : (bathMatrix x δ K)ᵀ = bathMatrix x δ K := by
    ext i j
    simp only [bathMatrix,transpose_apply,of_apply,kernel_even sk (x j) (x i)]
  have e : ∀ w, dotProduct w ((W*Wᵀ).mulVec w) ≤ bu K δ * dotProduct w w := by
    rw [show W*Wᵀ = _ from factor x d sk]
    exact row_quadratic b s r.br
  have y := response_bounds a d m h (fieldOf W u)
  have cs : Cᵀ = C := by
    ext i j
    exact congrArg (δ * ·) (cov_symm _ j i)
  have l := row_quadratic y.1 cs (fun i => (sum_le_sum fun j _ => y.2 i j).trans (r.er i))
    (W.mulVec v)
  have z := l.trans (mul_le_mul_of_nonneg_left (square_bound e v) r.e0)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,transpose_transpose,sub_mul,one_mul,mul_assoc]
  exact sub_le_sub_left z _

end Marked
end
end

/-! Dirichlet -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ} {Γ δ : ℝ} {x : Field n} {K : ℝ → ℝ}

theorem partial_prod_int (μ : Measure (Field n)) [IsFiniteMeasure μ] (f g : Jet n)
    (i : Fin (n+1)) : Integrable (fun u => f.grad u i * g.f u) μ := by
  apply (integrable_const (f.C*g.C)).mono' ((f.dm i).mul g.meas).aestronglyMeasurable
  filter_upwards with u
  change ‖f.grad u i * g.f u‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (f.dbound _ _) (g.bound _) (abs_nonneg _) f.pos

def divTerm (Γ δ h : ℝ) (W : Sq n) (g : Jet n) (i : Fin (n+1)) (u : Field n) :=
  driftScore Γ δ h W u i * g.f u - g.grad u i

theorem divergence_pair (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (f g : Jet n) (i : Fin (n+1)) :
    Integrable (fun u => f.f u * divTerm Γ δ h (root x δ K) g i u) (noiseLaw Γ δ h K x) ∧
    (∫ u, f.f u * divTerm Γ δ h (root x δ K) g i u ∂noiseLaw Γ δ h K x) =
      ∫ u, f.grad u i * g.f u ∂noiseLaw Γ δ h K x := by
  have := posterior_probability a d h sk x
  let μ := noiseLaw Γ δ h K x
  obtain ⟨l,_,e⟩ := posterior_ibp a d h sk x (jetMul f g) i
  have z : (fun u => f.f u * divTerm Γ δ h (root x δ K) g i u) =
      (fun u => (jetMul f g).f u * driftScore Γ δ h (root x δ K) u i) -
        (fun u => g.grad u i * f.f u) := by
    ext u
    simp only [Pi.sub_apply,divTerm,jetMul]
    ring
  have q : (fun u => (jetMul f g).grad u i) =
      (fun u => f.grad u i * g.f u) + (fun u => g.grad u i * f.f u) := by
    ext u
    simp only [Pi.add_apply,jetMul]
    ring
  rw [z]
  have m := partial_prod_int μ g f i
  refine ⟨l.sub m,?_⟩
  rw [integral_sub' l m,e,q,integral_add' (partial_prod_int μ f g i) m,add_sub_cancel_right]

def divergence (Γ δ h : ℝ) (W : Sq n) (g : Fin (n+1) → Jet n) (u : Field n) :=
  ∑ i, divTerm Γ δ h W (g i) i u

theorem posterior_form (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (f : Jet n) (g : Fin (n+1) → Jet n) :
    (∫ u, f.f u * divergence Γ δ h (root x δ K) g u ∂noiseLaw Γ δ h K x) =
      ∑ i, ∫ u, f.grad u i * (g i).f u ∂noiseLaw Γ δ h K x := by
  have b (i) := divergence_pair a d h sk x f (g i) i
  simp only [divergence,mul_sum]
  rw [integral_finsetSum _ fun i _ => (b i).1]
  exact sum_congr rfl (fun i _ => (b i).2)

theorem generator_nonnegative (a : 0 < Γ) (d : 0 < δ) (h : ℝ) (sk : Spectral K)
    (x : Field n) (f : Jet n) (g : Fin (n+1) → Jet n)
    (grad : ∀ i u, (g i).f u = f.grad u i) :
    0 ≤ ∫ u, f.f u * divergence Γ δ h (root x δ K) g u ∂noiseLaw Γ δ h K x := by
  rw [posterior_form a d h sk]
  exact sum_nonneg fun i _ => integral_nonneg (fun u => by
    change 0 ≤ f.grad u i * (g i).f u
    rw [grad]
    exact mul_self_nonneg _)

end Marked
end
end


#check Marked.first_white
#print axioms Marked.first_white
#check Marked.first_int
#print axioms Marked.first_int
#check Marked.white_ibp
#print axioms Marked.white_ibp
#check Marked.shifted_ibp
#print axioms Marked.shifted_ibp
#check Marked.joint_translate
#print axioms Marked.joint_translate
#check Marked.force_mean
#print axioms Marked.force_mean
#check Marked.disintegrated_score
#print axioms Marked.disintegrated_score
#check Marked.shifted_grad_int
#print axioms Marked.shifted_grad_int
#check Marked.disintegrated_grad
#print axioms Marked.disintegrated_grad
#check Marked.posterior_eval
#print axioms Marked.posterior_eval
#check Marked.posterior_int
#print axioms Marked.posterior_int
#check Marked.posterior_ibp
#print axioms Marked.posterior_ibp
#check Marked.score_partial
#print axioms Marked.score_partial
#check Marked.row_quadratic
#print axioms Marked.row_quadratic
#check Marked.square_bound
#print axioms Marked.square_bound
#check Marked.posterior_curvature
#print axioms Marked.posterior_curvature
#check Marked.partial_prod_int
#print axioms Marked.partial_prod_int
#check Marked.divergence_pair
#print axioms Marked.divergence_pair
#check Marked.posterior_form
#print axioms Marked.posterior_form
#check Marked.generator_nonnegative
#print axioms Marked.generator_nonnegative
