module
public import WeightedWronskianCriterion16
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F E:Type} [Field F] [Field E] [Algebra F E]
variable (D:Derivation F E E)
def triangle(g:E):ℕ→ℕ→E
  | 0,k=>if k=0 then g else 0
  | p+1,k=>D (triangle g p k)+(if k=0 then 0 else triangle g p (k-1))
theorem triangle_vanish (g:E){p k:ℕ}(gt:p<k):triangle D g p k=0:=by
  induction p generalizing k with
  | zero=>simp [triangle,Nat.ne_of_gt gt]
  | succ p ih=>rw [triangle,ih (by omega),ih (k:=k-1) (by omega),map_zero];simp
theorem triangle_diag (g:E)(p:ℕ):triangle D g p p=g:=by
  induction p with
  | zero=>simp [triangle]
  | succ p ih=>simp [triangle,triangle_vanish D g (Nat.lt_succ_self p),ih]

theorem honest_leibniz (g x:E)(p:ℕ):
    D^[p] (g*x)=∑k∈range (p+1),triangle D g p k*D^[k] x:=by
  induction p with
  | zero=>simp [triangle]
  | succ p ih=>
    rw [Function.iterate_succ_apply',ih,map_sum]
    have step (j:ℕ):triangle D g (p+1) j=D (triangle D g p j)+(if j=0 then 0 else triangle D g p (j-1)):=rfl
    simp_rw [Derivation.leibniz,smul_eq_mul,step,add_mul,Finset.sum_add_distrib]
    rw [add_comm];congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      simp only [triangle_vanish D g (Nat.lt_succ_self p),map_zero,zero_mul,add_zero]
      apply sum_congr rfl;intro j _;ring
    · conv_rhs => rw [Finset.sum_range_succ']
      simp [Function.iterate_succ_apply']
theorem wronskian_factor {N:ℕ}(g:E)(z:Fin N→E):
    det (ordinaryWronskian D (fun j=>g*z j))=g^N*det (ordinaryWronskian D z):=by
  let T:Matrix (Fin N) (Fin N) E:=fun k r=>triangle D g r.val k.val
  have prod:ordinaryWronskian D (fun j=>g*z j)=(ordinaryWronskian D z)*T:=by
    ext i r;rw [Matrix.mul_apply]
    change D^[r.val] (g*z i)=∑k:Fin N,D^[k.val] (z i)*triangle D g r.val k.val
    rw [honest_leibniz,Fin.sum_univ_eq_sum_range (fun k=>D^[k] (z i)*triangle D g r.val k) N]
    calc
      _=∑k∈range N,triangle D g r.val k*D^[k] (z i):=by
        apply sum_subset (Finset.range_mono r.isLt) (fun k hk h=>?_);rw [triangle_vanish D g (by simp only [Finset.mem_range,not_lt] at h;omega),zero_mul]
      _=_:=by apply sum_congr rfl;intro k hk;ring
  have upper:T.IsUpperTriangular:=fun i j h=>triangle_vanish D g h
  rw [prod,Matrix.det_mul,Matrix.det_of_isUpperTriangular upper]
  simp only [T,triangle_diag,prod_const,card_univ,Fintype.card_fin];ring
end EAC.ResultI.Weighted15.Wronskian16
end
