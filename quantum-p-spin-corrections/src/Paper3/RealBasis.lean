module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.IncidentNorm
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Matrix
open scoped Matrix.Norms.Operator
abbrev Mat (n : ℕ) := Matrix (Spin n) (Spin n) ℝ
variable {B : Mat n}
def col (h : B.IsHermitian) (i x : Spin n) := h.eigenvectorUnitary.val x i
def dot (v w : Spin n → ℝ) := ∑ x, v x*w x
def form (B : Mat n) (v : Spin n → ℝ) := dot v (B *ᵥ v)

theorem orth (h : B.IsHermitian) (x y : Spin n) :
    ∑ i, col h i x * col h i y = if x=y then 1 else 0 := by
  have he := congrArg (fun M : Mat n => M x y) (Unitary.coe_mul_star_self h.eigenvectorUnitary)
  simpa only [col,mul_apply,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_apply,
    star_trivial,one_apply] using he

theorem col_unit (h : B.IsHermitian) (i : Spin n) : energy (col h i) = 1 := by
  have he := congrArg (fun M : Mat n => M i i) (Unitary.coe_star_mul_self h.eigenvectorUnitary)
  simpa only [energy,col,sq,mul_apply,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_apply,
    star_trivial,one_apply,ite_true] using he

theorem row_unit (h : B.IsHermitian) (x : Spin n) : ∑ i, (col h i x)^2 = 1 := by
  simpa only [sq,ite_true] using orth h x x

theorem eigeneq (h : B.IsHermitian) (i : Spin n) :
    B *ᵥ (col h i) = h.eigenvalues i • col h i := by
  have he : col h i = (h.eigenvectorBasis i).ofLp := by
    funext x; exact h.eigenvectorUnitary_apply x i
  rw [he]
  exact h.mulVec_eigenvectorBasis i

theorem eigen_form (h : B.IsHermitian) (i : Spin n) : form B (col h i) = h.eigenvalues i := by
  rw [form,eigeneq,dot]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (col h i _) (h.eigenvalues i),← sq,← mul_sum]
  rw [← energy,col_unit,mul_one]

theorem parseval (h : B.IsHermitian) (v w : Spin n → ℝ) :
    ∑ i, dot v (col h i)*dot w (col h i) = dot v w := by
  have he (i : Spin n) : dot v (col h i)*dot w (col h i) =
      ∑ x, ∑ y, v x*w y*(col h i x*col h i y) := by
    rw [dot,dot,sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [sum_comm,dot]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp [← mul_sum,orth]

theorem parseval_sq (h : B.IsHermitian) (v : Spin n → ℝ) :
    ∑ i, (dot v (col h i))^2 = energy v := by
  simpa only [energy,sq,dot] using parseval h v v

theorem project (h : B.IsHermitian) (v : Spin n → ℝ) (i : Spin n) :
    dot (B *ᵥ v) (col h i) = h.eigenvalues i * dot v (col h i) := by
  have hs (x y) : B x y = B y x := by
    have hh := congrArg (fun M : Mat n => M y x) h.eq
    simpa only [conjTranspose_apply,star_trivial] using hh
  have he : dot (B *ᵥ v) (col h i) = dot v (B *ᵥ col h i) := by
    simp only [dot,mulVec,dotProduct,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs y x]; ring
  rw [he,eigeneq,dot,dot,mul_sum]
  exact sum_congr rfl fun x _ => by rw [Pi.smul_apply,smul_eq_mul]; ring

theorem expansion (h : B.IsHermitian) (v : Spin n → ℝ) :
    ∑ i, (dot v (col h i))^2*h.eigenvalues i = form B v := by
  rw [form,← parseval h]
  exact sum_congr rfl fun i _ => by rw [project];ring
end Paper3.Cut
