module

public import Mathlib.Analysis.Matrix.Normed
public import FullLoopEnvelope
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator
namespace Paper3.UnfrozenUpper

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def generator (k G : ℝ) : M2 := !![0,G;G,-k]
def flipMatrix : M2 := !![0,1;1,0]

def V (s G : ℝ) : M2 := !![s,-G;G,s]
def W (s G : ℝ) : M2 := !![s/(s^2+G^2),G/(s^2+G^2);-G/(s^2+G^2),s/(s^2+G^2)]

theorem V_mul_W {s : ℝ} (hs : 0<s) (G : ℝ) : V s G*W s G=1 := by
  have hh : s^2+G^2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V,W,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem W_mul_V {s : ℝ} (hs : 0<s) (G : ℝ) : W s G*V s G=1 := by
  have hh : s^2+G^2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V,W,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

def diagGen (k G : ℝ) : M2 := Matrix.diagonal ![lambda k G, -(k+lambda k G)]

theorem gen_diag_mul {k : ℝ} (hk : 0<k) (G : ℝ) :
    generator k G * V (k+lambda k G) G = V (k+lambda k G) G * diagGen k G := by
  obtain ⟨_,ha,_⟩ := lambda_spec hk G
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator,V,diagGen,Matrix.mul_apply,Fin.sum_univ_two] <;>
    nlinarith

theorem diag_transfer {k : ℝ} (hk : 0<k) (G ell : ℝ) :
    exp (ell • generator k G) =
      V (k+lambda k G) G *
      Matrix.diagonal ![Real.exp (ell*lambda k G),Real.exp (-(k+lambda k G)*ell)] *
      W (k+lambda k G) G := by
  let s := k+lambda k G
  have hs : 0<s := by dsimp [s]; linarith [(lambda_spec hk G).1]
  let U : M2ˣ := ⟨V s G,W s G,V_mul_W hs G,W_mul_V hs G⟩
  have h : generator k G = V s G*diagGen k G*W s G := by
    rw [← gen_diag_mul hk,Matrix.mul_assoc,V_mul_W hs,mul_one]
  have h' : ell • generator k G = ↑U * (ell • diagGen k G) * ↑U⁻¹ := by
    change _ = V s G * (ell • diagGen k G) * W s G
    rw [mul_smul_comm, smul_mul_assoc, ← h]
  rw [h',Matrix.exp_units_conj]
  congr 1
  change V s G * exp (ell • diagGen k G) = _
  congr 1
  unfold diagGen
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [Real.exp_eq_exp_ℝ, mul_comm, mul_neg, neg_mul]

theorem original_trace0 {k : ℝ} (hk : 0<k) (G ell : ℝ) :
    Matrix.trace (exp (ell • generator k G)) = trace0 k G ell := by
  let s := k+lambda k G
  have hs : 0<s := by dsimp [s]; linarith [(lambda_spec hk G).1]
  rw [diag_transfer hk,Matrix.trace_mul_cycle, W_mul_V hs,one_mul, Matrix.trace_diagonal]
  simp [Fin.sum_univ_two,trace0]


def twoSpin (s : Bool) : Fin 2 ≃ Paper3.Spin 1 :=
  (finTwoEquiv.trans (if s then Equiv.refl Bool else Equiv.swap false true)).trans
    (Equiv.funUnique (Fin 1) Bool).symm

theorem equiv_partition {k : ℝ} (hk : 0<k) (G ell : ℝ) (s : Bool) :
    Paper3.Cut.partition ell G (tilt k s) = trace0 k G ell / 2 := by
  let e := twoSpin s
  let r := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  let T := Paper3.Cut.op (ell • tilt k s) (ell*G)
  have hc : Continuous r := r.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hexp : r (exp T) = exp (r T) := map_exp r hc T
  have hR : r T = ell • generator k G := by
    ext i j
    fin_cases i <;> fin_cases j <;> cases s <;>
      simp [r,T,e,twoSpin,Paper3.Cut.op,Paper3.transverse,Paper3.flip,
        tilt,generator,Matrix.diagonal,Matrix.reindex_apply,Matrix.coe_reindexAlgEquiv,
        finTwoEquiv, funext_iff, Finset.filter_singleton] <;> norm_num
  have htrace (M : Paper3.Cut.Mat 1) : Matrix.trace (r M) = Matrix.trace M := by
    change (∑ i, M (e i) (e i)) = ∑ x : Paper3.Spin 1, M x x
    exact e.sum_comp (fun x => M x x)
  unfold Paper3.Cut.partition
  change Matrix.trace (exp T) / (2:ℝ)^1 = _
  rw [pow_one,← htrace (exp T),hexp,hR,original_trace0 hk]

theorem two_sign_trace {k : ℝ} (hk : 0<k) (G ell : ℝ) :
    Paper3.Cut.partition ell G (tilt k false) + Paper3.Cut.partition ell G (tilt k true) =
      trace0 k G ell := by
  rw [equiv_partition hk,equiv_partition hk]
  ring

end Paper3.UnfrozenUpper
