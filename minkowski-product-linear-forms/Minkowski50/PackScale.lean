module

public import Minkowski50.PackKeys
public import Minkowski50.PackPair
public import Minkowski50.Torus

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

open Real

def mu (x : Euc n) := (∑ i, x i) / (n:ℝ)
def dlog (x : Euc n) (i : Fin n) := x i - mu x
def scale (x : Euc n) : Vec n := fun i => exp (dlog x i)
def dil (A : Mat n) (x : Euc n) : Mat n := diagonal (scale x)*A
def fact (x : Euc n) (h : Rows n r) := exp (∑ j, dlog x (h j))

lemma dil_prod (hn : 0 < n) (x : Euc n) : ∏ i, scale x i = 1 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold scale
  rw [← exp_sum]
  simp [dlog,Finset.sum_sub_distrib,mu,h,mul_div_cancel₀]

lemma dil_det (hn : 0 < n) (A : Mat n) (x : Euc n) : (dil A x).det = A.det := by
  rw [dil,det_mul,det_diagonal,dil_prod hn,one_mul]

lemma fact_cont (h : Rows n r) : Continuous (fun x : Euc n => fact x h) := by
  unfold fact dlog mu; fun_prop

lemma scale_minor (A : Mat n) (x : Euc n) (U : Matrix (Fin n) (Fin r) ℝ)
    (h : Rows n r) :
    minor (dil A x * U) h = fact x h * minor (A*U) h := by
  unfold minor dil fact
  rw [Matrix.mul_assoc,exp_sum]
  have he : (diagonal (scale x)*(A*U)).submatrix h id =
      Matrix.of (fun i j => scale x (h i)*((A*U).submatrix h id) i j) := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [he,Matrix.det_mul_column]; rfl

def normal (S : Finset (Fin n)) : Euc n :=
  WithLp.toLp 2 (fun i => (S.card:ℝ)/n - if i ∈ S then 1 else 0)

def rows (h : Rows n r) := Finset.univ.image h

lemma rows_card {h : Rows n r} (hh : Function.Injective h) : (rows h).card = r := by
  rw [rows,Finset.card_image_of_injective _ hh,card_univ,Fintype.card_fin]

lemma fact_normal (x : Euc n) {h : Rows n r} (hh : Function.Injective h) :
    fact x h = exp (-⟪x,normal (rows h)⟫) := by
  unfold fact
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [normal,WithLp.ofLp_toLp,dotProduct,Pi.star_apply,star_trivial,sub_mul,
    ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_mem,univ_inter,
    ←Finset.mul_sum,dlog,Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    rows_card hh,mu]
  rw [rows, Finset.sum_image hh.injOn]
  ring

lemma gram_cauchy (A : Mat n) (x : Euc n) (p : Pack n) :
    gram (dil A x) p = (∑ h, (fact x h * (key A p).2 h)^2) / ((key A p).1.factorial : ℝ) := by
  change vol (dil A x*p.X) =
    (∑ h, (fact x h * |minor (A*p.X) h|)^2) / (p.k.factorial : ℝ)
  have hp : (p.k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [eq_div_iff hp,mul_comm]
  simpa [scale_minor,mul_pow] using gram_formula (dil A x*p.X)

lemma gram_cont (A : Mat n) (p : Pack n) : Continuous (fun x : Euc n => gram (dil A x) p) := by
  simp_rw [gram_cauchy]
  exact (continuous_finsetSum _ fun h _ => ((fact_cont h).mul continuous_const).pow 2).div_const _

end Inhomogeneous.Frame
end
