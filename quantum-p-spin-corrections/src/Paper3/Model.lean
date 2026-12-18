module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Gaussian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FunProp
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
namespace Paper3

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem exp_vec (d : ι → ℝ) (i : ι) : exp d i = Real.exp (d i) := by
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp (Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i) (continuous_apply i) d

theorem trConj (Q : unitary (Matrix ι ι ℝ)) (D : Matrix ι ι ℝ) :
    trace (Unitary.conjStarAlgAut ℝ _ Q D) = trace D := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem trExp {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    trace (exp A) = ∑ i, Real.exp (h.eigenvalues i) := by
  let Q := h.eigenvectorUnitary
  have hc : Continuous (Unitary.conjStarAlgAut ℝ _ Q) := by
    simp only [show ⇑(Unitary.conjStarAlgAut ℝ _ Q) = fun X => Q.val * X * star Q.val from rfl]
    fun_prop
  conv_lhs => rw [h.spectral_theorem]
  have eq := map_exp (Unitary.conjStarAlgAut ℝ _ Q) hc (diagonal (RCLike.ofReal ∘ h.eigenvalues))
  refine (congrArg trace eq.symm).trans ?_
  rw [trConj]
  refine (congrArg trace (Matrix.exp_diagonal (RCLike.ofReal ∘ h.eigenvalues))).trans ?_
  rw [trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

theorem trPow {A : Matrix ι ι ℝ} (h : A.IsHermitian) (m : ℕ) :
    trace (A^m) = ∑ i, h.eigenvalues i ^ m := by
  conv_lhs => rw [h.spectral_theorem]
  rw [← map_pow, trConj, diagonal_pow, trace_diagonal]
  simp

theorem trExp_bounds [Nonempty ι] {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    (Fintype.card ι:ℝ) * Real.exp (-‖A‖) ≤ trace (exp A) ∧
    trace (exp A) ≤ (Fintype.card ι:ℝ) * Real.exp ‖A‖ := by
  have hb (i : ι) : -‖A‖ ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ ‖A‖ := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i)
  rw [trExp h]
  constructor
  · simpa using sum_le_sum (s := univ) (fun i _ => Real.exp_le_exp.mpr (hb i).1)
  · simpa using sum_le_sum (s := univ) (fun i _ => Real.exp_le_exp.mpr (hb i).2)
end

variable {n p : ℕ}
def flip (i : Fin n) (x : Spin n) : Spin n := fun j => if j = i then !(x j) else x j
theorem flip_flip (i : Fin n) : Function.Involutive (flip i) := by
  intro x; funext j; by_cases hj : j = i <;> simp [flip,hj]

def transverse (n : ℕ) : Matrix (Spin n) (Spin n) ℝ :=
  Matrix.of fun x y => ∑ i : Fin n, if flip i x = y then (1:ℝ) else 0
theorem transverse_symm : (transverse n).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  simp only [conjTranspose_apply,star_trivial,transverse,of_apply]
  apply sum_congr rfl
  intro i _
  have hh : flip i y = x ↔ flip i x = y := (flip_flip i).eq_iff.trans eq_comm
  simp only [hh]

def H (Γ : ℝ) (g : Couplings n p) : Matrix (Spin n) (Spin n) ℝ :=
  -(diagonal (U g) + Γ • transverse n)
def gibbs (β Γ : ℝ) (g : Couplings n p) := (-β) • H Γ g
def Z (β Γ : ℝ) (g : Couplings n p) := trace (exp (gibbs β Γ g)) / (2:ℝ)^n
def pressure (n p : ℕ) (β Γ : ℝ) : ℝ :=
  (∫ g, Real.log (Z β Γ g) ∂disorder n p) / n

theorem gibbs_symm (β Γ : ℝ) (g : Couplings n p) : (gibbs β Γ g).IsHermitian :=
  ((isHermitian_diagonal _).add (transverse_symm.smul (IsSelfAdjoint.all Γ))).neg.smul
    (IsSelfAdjoint.all (-β))

theorem Z_bounds (β Γ : ℝ) (g : Couplings n p) :
    Real.exp (-‖gibbs β Γ g‖) ≤ Z β Γ g ∧ Z β Γ g ≤ Real.exp ‖gibbs β Γ g‖ := by
  have h := trExp_bounds (gibbs_symm β Γ g)
  rw [card_spin,Nat.cast_pow,Nat.cast_ofNat] at h
  unfold Z
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using h

theorem Z_pos (β Γ : ℝ) (g : Couplings n p) : 0 < Z β Γ g :=
  (Real.exp_pos _).trans_le (Z_bounds β Γ g).1

theorem log_bound (β Γ : ℝ) (g : Couplings n p) : |Real.log (Z β Γ g)| ≤ ‖gibbs β Γ g‖ := by
  have h := Z_bounds β Γ g
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le (Z_pos β Γ g)).mpr h.1,
    (Real.log_le_iff_le_exp (Z_pos β Γ g)).mpr h.2⟩

theorem continuous_U : Continuous (fun g : Couplings n p => U g) := by
  unfold U; fun_prop

theorem continuous_Z (β Γ : ℝ) : Continuous (fun g : Couplings n p => Z β Γ g) := by
  have hd := (continuous_U (n:=n) (p:=p)).matrix_diagonal
  have hc : Continuous (fun g : Couplings n p => gibbs β Γ g) :=
    (continuous_const (y := -β)).smul (hd.add (continuous_const (y := Γ • transverse n))).neg
  exact (exp_continuous.comp hc).matrix_trace.div_const _

theorem U_integrable (x : Spin n) : Integrable (fun g => U g x) (disorder n p) := by
  unfold U
  apply integrable_finsetSum
  intro w _
  apply Integrable.const_mul
  have hi : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact (measurePreserving_eval (fun _ : Word n p => gaussianReal 0 1) w).integrable_comp
    hi.aestronglyMeasurable |>.mpr hi

theorem log_integrable (n p : ℕ) (β Γ : ℝ) :
    Integrable (fun g => Real.log (Z β Γ g)) (disorder n p) := by
  have hsum := integrable_finsetSum univ (fun x _ => (U_integrable (p:=p) (n:=n) x).norm)
  have hcont := (continuous_Z (n:=n) (p:=p) β Γ).log (fun g => (Z_pos β Γ g).ne')
  refine ((hsum.add (integrable_const ‖Γ • transverse n‖)).const_mul ‖-β‖).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  refine (log_bound _ _ _).trans ?_
  unfold gibbs H
  simp only [norm_smul,norm_neg,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le (diagonal (U g)) (Γ • transverse n)).trans (add_le_add ?_ (le_of_eq (norm_smul Γ (transverse n))))
  rw [linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun x _ => norm_nonneg (U g x))).mpr
  intro i
  exact single_le_sum (fun j _ => norm_nonneg (U g j)) (mem_univ i)

theorem Z_static (β : ℝ) (g : Couplings n p) :
    Z β 0 g = (∑ x, Real.exp (β * U g x)) / (2:ℝ)^n := by
  simp [Z,gibbs,H,← Matrix.diagonal_smul, Matrix.exp_diagonal, trace_diagonal,Real.exp_eq_exp_ℝ]
end Paper3
