module
public import WeightedWronskianFactor16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F E:Type} [Field F] [Field E] [Algebra F E]
variable (D:Derivation F E E)
def speedT (a:E):ℕ→ℕ→E
  | 0,k=>if k=0 then 1 else 0
  | p+1,k=>a*D (speedT a p k)+(if k=0 then 0 else a*speedT a p (k-1))
theorem speed_vanish (a:E){p k:ℕ}(gt:p<k):speedT D a p k=0:=by
  induction p generalizing k with
  | zero=>simp [speedT,Nat.ne_of_gt gt]
  | succ p ih=>rw [speedT,ih (by omega),ih (k:=k-1) (by omega),map_zero];simp
theorem speed_diag (a:E)(p:ℕ):speedT D a p p=a^p:=by
  induction p with
  | zero=>simp [speedT]
  | succ p ih=>simp [speedT,speed_vanish D a (Nat.lt_succ_self p),ih,pow_succ,mul_comm]

theorem speed_jets (a x:E)(p:ℕ):
    (a • D : Derivation F E E)^[p] x=∑k∈range (p+1),speedT D a p k*D^[k] x:=by
  induction p with
  | zero=>simp [speedT]
  | succ p ih=>
    rw [Function.iterate_succ_apply',ih,Derivation.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
    have step (j:ℕ):speedT D a (p+1) j=a*D (speedT D a p j)+(if j=0 then 0 else a*speedT D a p (j-1)):=rfl
    simp_rw [Derivation.leibniz,smul_eq_mul,step,add_mul,mul_add,Finset.sum_add_distrib]
    rw [add_comm];congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      simp only [speed_vanish D a (Nat.lt_succ_self p),map_zero,mul_zero,zero_mul,add_zero]
      apply sum_congr rfl;intro j _;ring
    · conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,if_true,zero_mul,add_zero,Function.iterate_succ_apply']
      apply sum_congr rfl;intro j _;ring

theorem wronskian_speed {N:ℕ}(a:E)(z:Fin N→E):
    det (ordinaryWronskian (a • D) z)=a^(∑i:Fin N,i.val)*det (ordinaryWronskian D z):=by
  let T:Matrix (Fin N) (Fin N) E:=fun k r=>speedT D a r.val k.val
  have prod:ordinaryWronskian (a • D) z=(ordinaryWronskian D z)*T:=by
    ext i r;rw [Matrix.mul_apply]
    change (a • D:Derivation F E E)^[r.val] (z i)=∑k:Fin N,D^[k.val] (z i)*speedT D a r.val k.val
    rw [speed_jets,Fin.sum_univ_eq_sum_range (fun k=>D^[k] (z i)*speedT D a r.val k) N]
    calc
      _=∑k∈range N,speedT D a r.val k*D^[k] (z i):=by
        apply sum_subset (Finset.range_mono r.isLt) (fun k hk h=>?_);rw [speed_vanish D a (by simp only [Finset.mem_range,not_lt] at h;omega),zero_mul]
      _=_:=by apply sum_congr rfl;intro k hk;ring
  have upper:T.IsUpperTriangular:=fun i j h=>speed_vanish D a h
  rw [prod,Matrix.det_mul,Matrix.det_of_isUpperTriangular upper]
  simp only [T,speed_diag,←Finset.prod_pow_eq_pow_sum];ring
end EAC.ResultI.Weighted15.Wronskian16
end
