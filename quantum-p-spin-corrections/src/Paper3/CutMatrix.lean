module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.TraceControl
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {A : Spin n → Prop} {R : ℕ} {c : ℝ}
def op (V : Spin n → ℝ) (c : ℝ) : Mat n := diagonal V + c • transverse n
def trim (A : Spin n → Prop) (V : Spin n → ℝ) (c : ℝ) : Mat n :=
  diagonal V + c • (Matrix.of fun x y => if A x ∨ A y then (0:ℝ) else transverse n x y)
def hop (u : Spin n → ℝ) := ∑ x, u x * ∑ i, u (flip i x)
theorem op_symm (V : Spin n → ℝ) (c : ℝ) : (op V c).IsHermitian :=
  (isHermitian_diagonal _).add (transverse_symm.smul (IsSelfAdjoint.all c))

theorem trim_symm (A : Spin n → Prop) (V : Spin n → ℝ) (c : ℝ) :
    (trim A V c).IsHermitian := by
  apply (isHermitian_diagonal V).add
  apply IsHermitian.smul _ (IsSelfAdjoint.all c)
  ext x y
  have hh : transverse n y x = transverse n x y := by
    simpa only [conjTranspose_apply,star_trivial] using
      congrArg (fun M : Mat n => M x y) (transverse_symm (n:=n)).eq
  simp only [conjTranspose_apply,star_trivial,of_apply,hh,or_comm]

theorem op_vec (V u : Spin n → ℝ) (c : ℝ) (x : Spin n) :
    (op V c *ᵥ u) x = V x*u x + c * ∑ i, u (flip i x) := by
  rw [op,add_mulVec,smul_mulVec,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  congr 1
  simp only [mulVec,dotProduct,transverse,of_apply,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem op_form (V u : Spin n → ℝ) (c : ℝ) :
    form (op V c) u = (∑ x, (u x)^2 * V x) + c*hop u := by
  rw [form,dot,hop,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [op_vec];ring

theorem free_form (u : Spin n → ℝ) (c : ℝ) : form (op 0 c) u = c*hop u := by simp [op_form]

theorem trim_form (A : Spin n → Prop) (V u : Spin n → ℝ) (c : ℝ) :
    form (trim A V c) u = (∑ x, (u x)^2 * V x) + c*hop (low A u) := by
  rw [form,dot,hop,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [trim,add_mulVec,smul_mulVec,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  have he : u x * ((Matrix.of fun x y => if A x ∨ A y then (0:ℝ) else transverse n x y) *ᵥ u) x =
      low A u x * (∑ i, low A u (flip i x)) := by
    rw [show (∑ i, low A u (flip i x)) = (transverse n *ᵥ low A u) x by
      simp only [mulVec,dotProduct,transverse,of_apply,sum_mul];rw [sum_comm];simp [ite_mul]]
    simp only [mulVec,dotProduct,of_apply,mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hx : A x <;> by_cases hy : A y <;> simp [hx,hy,low]
  linarith [congrArg (fun q => c*q) he]

theorem hop_gap (A : Spin n → Prop) (u : Spin n → ℝ) :
    hop u = (∑ x, u x*applyMask (incident A) u x) + hop (low A u) := by
  rw [hop,hop,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [applyMask,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hx : A x <;> by_cases hy : A (flip i x) <;> simp [hx,hy,low,incident]

theorem restore (h : narrow A R) (V : Spin n → ℝ) (hc : 0 ≤ c) :
    trace (exp (op V c)) ≤ Real.exp (c*(2*Real.sqrt (n*(R:ℝ)))) * trace (exp (trim A V c)) := by
  apply perturb (op_symm V c) (trim_symm A V c)
  intro u
  rw [op_form,trim_form,hop_gap A u]
  linarith [mul_le_mul_of_nonneg_left (incident_form h u) hc]

theorem trimmed (A : Spin n → Prop) (V f : Spin n → ℝ) (c E : ℝ)
    (hi : ∀ x, A x → V x ≤ f x) (hl : ∀ x, ¬A x → V x ≤ E) :
    trace (exp (trim A V c)) ≤ (∑ x, Real.exp (f x)) + Real.exp E * trace (exp (op (0 : Spin n → ℝ) c)) := by
  apply two_parts A f (trim_symm _ _ _) (op_symm _ _)
  intro u
  rw [trim_form,free_form,← add_assoc]
  apply add_le_add_left
  rw [energy,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : A x
  · simpa [part,low,hx] using mul_le_mul_of_nonneg_left (hi x hx) (sq_nonneg (u x))
  simpa [part,low,hx,mul_comm E] using mul_le_mul_of_nonneg_left (hl x hx) (sq_nonneg (u x))
end Paper3.Cut
