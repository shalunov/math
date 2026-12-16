module

public import SeedFilter
public import SeedScale

@[expose] public section


/-! A heralded local product instrument on all parties. The two endpoints
retain their output qubits. Unused parties' equal rows leave harmless
spectators; no postselection on a nonlocal measurement is used. -/
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L]
    {D E G : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
    [∀ p, Fintype (E p)] [∀ p, DecidableEq (E p)]
    [∀ p, Fintype (G p)] [∀ p, DecidableEq (G p)]

def tensor (S : ∀ p, Matrix (D p) (E p) ℂ) : Matrix (Product D) (Product E) ℂ :=
  Matrix.of fun r t => ∏ p, S p (r p) (t p)

lemma tensor_mul (S : ∀ p, Matrix (D p) (E p) ℂ) (T : ∀ p, Matrix (E p) (G p) ℂ) :
    tensor S * tensor T = tensor (fun p => S p * T p) := by
  ext r t
  simp only [tensor,of_apply,mul_apply,prod_mul_distrib,Fintype.prod_sum]

lemma tensor_star (S : ∀ p, Matrix (D p) (E p) ℂ) :
    (tensor S)ᴴ = tensor (fun p => (S p)ᴴ) := by ext;simp [tensor]

lemma tensor_one : tensor (fun p => (1 : Matrix (D p) (D p) ℂ)) = 1 := by
  ext r t
  simp only [tensor,of_apply,one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

lemma tensor_nonneg {T : ∀ p, Matrix (D p) (D p) ℂ} (hT : ∀ p, 0 ≤ T p) :
    0 ≤ tensor T := by
  let R := fun p => CFC.sqrt (T p)
  have h (p : L) : (R p)ᴴ * R p = T p := by
    have e : (R p)ᴴ = R p := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
    rw [e]; exact CFC.sqrt_mul_sqrt_self _ (hT p)
  have t := (posSemidef_conjTranspose_mul_self (tensor R)).nonneg
  simpa only [tensor_star,tensor_mul,h] using t

lemma tensor_sum (T : ∀ p, Bool → Matrix (D p) (D p) ℂ) :
    (∑ x : L → Bool, tensor (fun p => T p (x p))) = tensor (fun p => ∑ b, T p b) := by
  ext r t
  simp only [tensor,Matrix.sum_apply,Matrix.of_apply,Fintype.prod_sum]

abbrev Try (D : L → Type) := ∀ p, Matrix Bool (D p) ℂ
def herald (M : Try D) : Matrix (L → Bool) (Product D) ℂ :=
  tensor (D:=fun _ => Bool) (E:=D) (fun p => localOp (M p))

lemma herald_contraction (M : Try D) : (herald M)ᴴ * herald M ≤ 1 := by
  let T : ∀ p, Bool → Matrix (D p) (D p) ℂ := fun p b =>
    if b then (localOp (M p))ᴴ * localOp (M p) else (failure (M p))ᴴ * failure (M p)
  have ht (p : L) (b : Bool) : 0 ≤ T p b := by
    cases b <;> exact (posSemidef_conjTranspose_mul_self _).nonneg
  have hc (p : L) : (∑ b, T p b) = 1 := by
    rw [Fintype.sum_bool]
    exact local_complete _
  have h : ∑ x : L → Bool, tensor (fun p => T p (x p)) = 1 := by
    rw [tensor_sum];simp only [hc,tensor_one]
  have hh := single_le_sum (s:=univ) (f:=fun x : L → Bool => tensor (fun p => T p (x p)))
    (fun x _ => tensor_nonneg (fun p => ht p (x p))) (mem_univ (fun _ => true))
  rw [h] at hh
  rw [herald,tensor_star,tensor_mul]
  exact hh

def matrixRows {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ) : Try D :=
  fun p => Matrix.of fun q t => covRows (i:=i) (j:=j) x a b (q,q) p t

lemma row_loc {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ)
    (e : L → Bool) (p : L) (t : D p) :
    matrixRows (i:=i) (j:=j) x a b p (e p) t = covRows (i:=i) (j:=j) x a b (e i,e j) p t := by
  by_cases hi : p = i
  · subst p; simp [matrixRows,covRows]
  by_cases hj : p = j
  · subst p; simp [matrixRows,covRows,hi]
  simp [matrixRows,covRows,hi,hj]

def bell (i j : L) (r : ℂ) : (L → Bool) → ℂ := fun e => pair r (e i,e j)

lemma filter_action {i j : L} (x : Cov D) (a : Bool → D i → ℂ) (b : Bool → D j → ℂ)
    (v : Product D → ℂ) (e : L → Bool) :
    ((herald (matrixRows (i:=i) (j:=j) x a b)).mulVec v) e =
      (∏ p, (scale (matrixRows (i:=i) (j:=j) x a b p):ℂ)) *
        ((edgeMatrix (i:=i) (j:=j) x a b).mulVec v) (e i,e j) := by
  rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,mul_sum]
  apply sum_congr rfl;intro t _
  simp only [herald,tensor,localOp,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul,
    smul_eq_mul,prod_mul_distrib,row_loc,edgeMatrix,mul_assoc]

theorem local_bell {v : Product D → ℂ} {i j : L} (he : Edge v i j) :
    ∃ (M : Try D) (r : ℂ), r ≠ 0 ∧
      (∀ p, (localOp (M p))ᴴ * localOp (M p) + (failure (M p))ᴴ * failure (M p) = 1) ∧
      (herald M)ᴴ * herald M ≤ 1 ∧ (herald M).mulVec v = bell i j r := by
  obtain ⟨x,a,b,r,hr,hf⟩ := raw_filter he
  let M := matrixRows (i:=i) (j:=j) x a b
  let c := ∏ p, (scale (M p):ℂ)
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast (scale_pos (M p)).ne'
  refine ⟨M,c*r,mul_ne_zero hc hr,fun p => local_complete _,herald_contraction M,?_⟩
  funext e
  rw [show M = matrixRows (i:=i) (j:=j) x a b from rfl,filter_action,hf]
  by_cases h : e i=e j <;> simp [bell,pair,h,c,M]

#print axioms local_bell
end Marginal.Seed
end
