module

public import Minkowski50.Strips
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Minkowski50.RoundLink

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def Selector.cov (s : Selector A) : Mat n :=
  Matrix.of fun i j => ∫ x, s.physical x i * s.physical x j ∂μ n

def Selector.tensor (s : Selector A) : Mat n :=
  s.cov - (M A / n) • (1 : Mat n)

def form (H : Mat n) (y : Vec n) := y ⬝ᵥ H *ᵥ y

lemma form_sum (H : Mat n) (y : Vec n) :
    form H y = ∑ i, ∑ j, H i j * (y i*y j) := by
  simp only [form,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma Selector.trace_cov (s : Selector A) : s.cov.trace = M A := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => s.physical x i * s.physical x i) (μ n) :=
    fun i _ => s.pair i i
  change (∑ i, ∫ x, s.physical x i * s.physical x i ∂μ n) = _
  rw [←integral_finsetSum _ hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [s.dist x,squared,Selector.physical,sq]

lemma Selector.trace_tensor (s : Selector A) (hn : 0 < n) : s.tensor.trace = 0 := by
  rw [Selector.tensor,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one, s.trace_cov]
  simp [Nat.ne_of_gt hn]

lemma Selector.integral_form (s : Selector A) (H : Mat n) :
    (∫ x, form H (s.physical x) ∂μ n) = ∑ i, ∑ j, H i j * s.cov i j := by
  have hi (i : Fin n) : ∀ j ∈ Finset.univ, Integrable
      (fun x => H i j * (s.physical x i * s.physical x j)) (μ n) :=
    fun j _ => (s.pair i j).const_mul _
  simp_rw [form_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finsetSum _ (hi i)]
  apply Finset.sum_congr rfl;intro j _
  exact integral_const_mul _ _

lemma Selector.projection_form (s : Selector A) (ha : A.det ≠ 0) (z : Vec n) :
    (∫ x, s.projected z x ∂μ n) = form s.cov (dual A *ᵥ z) := by
  let y := dual A *ᵥ z
  let P : Mat n := Matrix.of fun i j => y i * y j
  have he (x : Tor n) : s.projected z x = form P (s.physical x) := by
    unfold Selector.projected
    rw [←exact_dual ha, _root_.sq,form_sum]
    change (y ⬝ᵥ s.physical x) * (y ⬝ᵥ s.physical x) = _
    rw [dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    simp only [P,Matrix.of_apply];ring
  simp_rw [he]
  rw [s.integral_form P,form_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  exact mul_comm _ _

lemma Selector.tensor_projection (s : Selector A) (ha : A.det ≠ 0) (z : Vec n) :
    form s.tensor (dual A *ᵥ z) =
      (∫ x, s.projected z x ∂μ n) - squared (dual A *ᵥ z) * (M A/n) := by
  rw [s.projection_form ha]
  unfold Selector.tensor form
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,mul_comm (M A / n)]
  simp [squared,dotProduct,sq]

lemma Selector.tensor_norm (s : Selector A) (hn : 0 < n) :
    (∫ x, form s.tensor (s.physical x) ∂μ n) = ∑ i, ∑ j, (s.tensor i j)^2 := by
  rw [s.integral_form]
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  have he (i : Fin n) : (∑ j, s.tensor i j * s.cov i j) - ∑ j, s.tensor i j^2 =
      s.tensor i i * (M A/n) := by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [Selector.tensor];ring
    · intro j _ hj
      simp [Selector.tensor,Matrix.one_apply,Ne.symm hj,sq]
    · simp
  simp_rw [he]
  rw [←Finset.sum_mul,show (∑ i, s.tensor i i) = 0 from s.trace_tensor hn,zero_mul]

lemma Selector.tensor_pos (s : Selector A) (hn : 0 < n) (hne : s.tensor ≠ 0) :
    0 < (∫ x, 2 * form s.tensor (s.physical x) ∂μ n) := by
  rw [integral_const_mul,s.tensor_norm hn]
  apply mul_pos (by norm_num)
  have he : ∃ i j, s.tensor i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := he
  exact sum_pos' (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    ⟨i,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hij⟩⟩

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def pulse (H : Mat n) (t : ℝ) : Mat n := 1 + t • H

@[simp] lemma pulse_zero (H : Mat n) : pulse H 0 = 1 := by simp [pulse]

lemma pulse_ct (H : Mat n) : Continuous (pulse H) := by unfold pulse;fun_prop

lemma pulse_limit (H : Mat n) : Tendsto (pulse H) (𝓝 0) (𝓝 1) := by
  simpa using (pulse_ct H).continuousAt (x:=0) |>.tendsto

def amp (H : Mat n) (t : ℝ) :=
  ∑ i, ∑ j, |(Hᵀ + H + t • (Hᵀ*H)) i j|

lemma amp_ct (H : Mat n) : Continuous (amp H) := by unfold amp;fun_prop

lemma pulse_drift (H : Mat n) (t : ℝ) : drift (pulse H t) = |t| * amp H t := by
  have he : (pulse H t)ᵀ*pulse H t - 1 = t • (Hᵀ + H + t • (Hᵀ*H)) := by
    simp only [pulse,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_add]
    abel
  rw [drift,he]
  simp [amp,Finset.mul_sum,abs_mul]

lemma pulse_sq (H : Mat n) (v : Vec n) :
    HasDerivAt (fun t => squared (pulse H t *ᵥ v)) (2 * form H v) 0 := by
  simp only [pulse,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    squared,Pi.add_apply,Pi.smul_apply,smul_eq_mul,form,dotProduct,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' (0:ℝ)).mul_const ((H *ᵥ v) i)).const_add (v i)).pow 2 using 1 <;> try rfl
  norm_num
  ring

lemma pulse_entry (H : Mat n) (i j : Fin n) :
    HasDerivAt (fun t => pulse H t i j) (H i j) 0 := by
  simpa [pulse] using ((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add ((1:Mat n) i j)

lemma pulse_prod (H : Mat n) (σ : Equiv.Perm (Fin n)) :
    HasDerivAt (fun t => ∏ i, pulse H t (σ i) i) (if σ = 1 then H.trace else 0) 0 := by
  have he : ∀ i ∈ Finset.univ, HasDerivAt (fun t => pulse H t (σ i) i) (H (σ i) i) 0 :=
    fun i _ => pulse_entry H _ _
  convert HasDerivAt.fun_finsetProd he using 1 <;> try rfl
  rw [pulse_zero]
  by_cases hs : σ = 1
  · subst σ; simp [Matrix.trace,Matrix.one_apply]
  rw [if_neg hs]
  symm
  apply Finset.sum_eq_zero; intro i _
  have hh : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! h
    refine hs (Equiv.ext fun j => ?_)
    change σ j = j
    by_cases he' : j = i
    · subst j
      by_contra h'
      exact h' (σ.injective (h (σ i) h'))
    exact h j he'
  obtain ⟨j,hj,hj'⟩ := hh
  rw [Finset.prod_eq_zero (i:=j) (mem_erase.mpr ⟨hj,mem_univ _⟩) (by simp [Matrix.one_apply,hj']),
    zero_smul]

lemma pulse_det (H : Mat n) : HasDerivAt (fun t => (pulse H t).det) H.trace 0 := by
  simp_rw [Matrix.det_apply']
  have he : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      HasDerivAt (fun t => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ∏ i, pulse H t (σ i) i)
        ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * if σ = 1 then H.trace else 0) 0 :=
    fun σ _ => (pulse_prod H σ).const_mul _
  convert HasDerivAt.fun_sum he using 1 <;> try rfl
  simp [mul_ite]

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


lemma pulse_slope (ha : A.det ≠ 0) (H : Mat n) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x : Tor n,
      ‖t⁻¹ * (Q (pulse H t * A) x - Q A x)‖ ≤ (amp H 0 + 1) * Q A x := by
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), drift (pulse H t) < 1 :=
    (drift_cont.continuousAt.tendsto.comp (pulse_limit H)).eventually (Iio_mem_nhds (by simp [drift]))
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), amp H t < amp H 0 + 1 :=
    (amp_ct H).continuousAt.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht' hne
  intro x
  have h := Q_drift_bound ha (pulse H t) ht.le x
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  have ht0 : t ≠ 0 := hne
  rw [pulse_drift,abs_inv, ← mul_assoc, ← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht0),one_mul]
  exact mul_le_mul_of_nonneg_right ht'.le (Q_nonnegative _ _)

lemma pulse_M (ha : A.det ≠ 0) (H : Mat n) (s : Selector A) :
    HasDerivAt (fun t => M (pulse H t * A))
      (∫ x, 2 * form H (s.physical x) ∂μ n) 0 := by
  let F : ℝ → Tor n → ℝ := fun t x => t⁻¹ * (Q (pulse H t * A) x - Q A x)
  have hp : ∀ᵐ x ∂μ n, Tendsto (fun t => F t x) (𝓝[≠] 0) (𝓝 (2*form H (s.physical x))) := by
    filter_upwards [stay_near ha s] with x hx
    have hh := hasDerivAt_iff_tendsto_slope_zero.mp (pulse_sq H (s.physical x))
    simp only [zero_add,pulse_zero,Matrix.one_mulVec,smul_eq_mul] at hh
    apply hh.congr'
    filter_upwards [((pulse_limit H).eventually hx).filter_mono nhdsWithin_le_nhds] with t ht
    simp only [F,ht,s.dist x, Selector.physical]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x => (amp H 0 + 1) * Q A x)
    (.of_forall fun t => ((cont_Q _).sub (cont_Q _)).const_mul _ |>.aestronglyMeasurable)
    ((pulse_slope ha H).mono (fun _ h => ae_of_all _ h))
    ((Q_integrable A).const_mul _) hp
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ht.congr'
  apply Eventually.of_forall;intro t
  simp only [F,M, Pi.sub_apply, integral_const_mul, integral_sub (Q_integrable _) (Q_integrable _),zero_add,
    pulse_zero,Matrix.one_mul,smul_eq_mul]

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def shrink (H : Mat n) (t : ℝ) := ((pulse H t).det ^ (n:ℝ)⁻¹)⁻¹
def swing (H : Mat n) (t : ℝ) := shrink H t • pulse H t

@[simp] lemma shrink_zero (H : Mat n) : shrink H 0 = 1 := by simp [shrink]
@[simp] lemma swing_zero (H : Mat n) : swing H 0 = 1 := by simp [swing]

lemma shrink_deriv {H : Mat n} (h : H.trace = 0) : HasDerivAt (shrink H) 0 0 := by
  have hp := (pulse_det H).rpow_const (p:=(n:ℝ)⁻¹) (Or.inl (by simp))
  simpa [h, shrink,Pi.inv_def] using! hp.inv (by simp)

lemma swing_limit {H : Mat n} (h : H.trace = 0) : Tendsto (swing H) (𝓝 0) (𝓝 1) := by
  have he := (shrink_deriv h).continuousAt.tendsto.smul (pulse_limit H)
  simpa [shrink_zero,Pi.smul_def,swing] using! he

lemma pulse_det_pos (H : Mat n) : ∀ᶠ t in 𝓝 0, 0 < (pulse H t).det :=
  (pulse_det H).continuousAt.eventually (Ioi_mem_nhds (by simp))

lemma swing_det (H : Mat n) (hn : 0 < n) : ∀ᶠ t in 𝓝 0, (swing H t).det = 1 := by
  filter_upwards [pulse_det_pos H] with t ht
  rw [swing,shrink,Matrix.det_smul,Fintype.card_fin,inv_pow,
    Real.rpow_inv_natCast_pow ht.le hn.ne',inv_mul_cancel₀ ht.ne']

lemma scalar_M (ha : A.det ≠ 0) {a : ℝ} (hh : a ≠ 0) : M (a • A) = a^2*M A := by
  have hd : (a • A).det ≠ 0 := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hh) ha
  have hi := speed_M hd a⁻¹
  rw [inv_smul_smul₀ hh,inv_pow,← div_eq_inv_mul] at hi
  exact le_antisymm (speed_M ha a) (by rw [mul_comm];exact (le_div_iff₀ (sq_pos_of_ne_zero hh)).mp hi)

lemma shrink_preserve {H : Mat n} (h : H.trace = 0) {f : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u 0) :
    HasDerivAt (fun t => shrink H t ^ 2 * f t) u 0 := by
  simpa using ((shrink_deriv h).fun_pow 2).fun_mul hf

lemma swing_M (ha : A.det ≠ 0) {H : Mat n} (h : H.trace = 0) (s : Selector A) :
    HasDerivAt (fun t => M (swing H t * A))
      (∫ x, 2 * form H (s.physical x) ∂μ n) 0 := by
  apply (shrink_preserve h (pulse_M ha H s)).congr_of_eventuallyEq
  filter_upwards [pulse_det_pos H] with t ht
  simp only [swing, Matrix.smul_mul]
  exact scalar_M (by rw [Matrix.det_mul];exact mul_ne_zero ht.ne' ha)
    (by unfold shrink; positivity)

lemma swing_sq {H : Mat n} (h : H.trace = 0) (v : Vec n) :
    HasDerivAt (fun t => squared (swing H t *ᵥ v)) (2 * form H v) 0 := by
  simp only [swing,Matrix.smul_mulVec,sqScale]
  exact shrink_preserve h (pulse_sq H v)

lemma positive_right {f : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u 0) (hu : 0 < u) :
    ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
  have he := ((hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (Ioi_mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin,he] with t ht ht'
  change 0 < t⁻¹ • (f (0+t) - f 0) at ht'
  rw [smul_eq_mul,zero_add,mul_pos_iff_of_pos_left (inv_pos.mpr (show 0<t from ht)),
    sub_pos] at ht'
  exact ht'

lemma negative_right {f : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u 0) (hu : u < 0) :
    ∀ᶠ t in 𝓝[>] 0, f t < f 0 := by
  simpa using positive_right hf.neg (neg_pos.mpr hu)

end Inhomogeneous.Frame
end
