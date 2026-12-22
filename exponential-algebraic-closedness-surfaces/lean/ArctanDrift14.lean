module
public import PoleRolle14
public import Mathlib.Analysis.Analytic.Polynomial
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

def apoly {n : ℕ} (c : Fin n→ℝ[X]) (t : ℝ) := ∑i,(c i).eval t*Real.arctan t^i.val

theorem apoly_analytic {n : ℕ} (c : Fin n→ℝ[X]) : AnalyticOnNhd ℝ (apoly c) univ := by
  intro t _
  unfold apoly;apply Finset.analyticAt_fun_sum
  intro i _
  exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (c i)) t (mem_univ _)).mul ((atan_analytic t).pow _)

def aDer {n : ℕ} (c : Fin n→ℝ[X]) (t : ℝ) :=
  ∑i, ((c i).derivative.eval t*Real.arctan t^i.val +
    (c i).eval t*(i.val*Real.arctan t^(i.val-1)*(1+t^2)⁻¹))

theorem apoly_deriv {n : ℕ} (c : Fin n→ℝ[X]) (t : ℝ) : HasDerivAt (apoly c) (aDer c t) t := by
  unfold apoly aDer
  apply HasDerivAt.fun_sum
  intro i _
  convert! ((c i).hasDerivAt t).mul ((Real.hasDerivAt_arctan' t).pow i.val) using 1 <;> ring

def denomPoly : ℝ[X] := 1+X^2
def shiftPoly (k p : ℝ[X]) := denomPoly*(k*p.derivative-k.derivative*p)
def reduceA {n : ℕ} (c : Fin (n+1)→ℝ[X]) (i : Fin n) :=
  shiftPoly (c (Fin.last n)) (c i.castSucc) +
   (c (Fin.last n))*C (i.val+1:ℝ)*c i.succ

theorem eval_drift {n : ℕ} (c : Fin (n+1)→ℝ[X]) (t : ℝ) :
    apoly (reduceA c) t=(1+t^2)*((c (Fin.last n)).eval t*aDer c t -
      (c (Fin.last n)).derivative.eval t*apoly c t) := by
  let k := c (Fin.last n)
  let Y := Real.arctan t
  let b := 1+t^2
  have bn : b≠0 := by dsimp [b];positivity
  let A := fun i : Fin (n+1) => (shiftPoly k (c i)).eval t*Y^i.val
  let D := fun i : Fin (n+1) => k.eval t*(c i).eval t*i.val*Y^(i.val-1)
  have big : (1+t^2)*(k.eval t*aDer c t-k.derivative.eval t*apoly c t) =
       (∑i,A i)+(∑i,D i) := by
    unfold aDer apoly
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [A,D,shiftPoly,denomPoly,eval_mul,eval_add,eval_one,eval_pow,eval_X,eval_sub,Y]
    field_simp;ring
  rw [big,Fin.sum_univ_castSucc A,Fin.sum_univ_succ D]
  have az : A (Fin.last n)=0 := by simp [A,k,shiftPoly,mul_comm]
  have dz : D 0=0 := by simp [D]
  rw [az,dz,add_zero,zero_add,←Finset.sum_add_distrib]
  unfold apoly
  apply Finset.sum_congr rfl
  intro i _
  simp only [reduceA,A,D,k,eval_add,eval_mul,eval_C,Fin.val_castSucc,Fin.val_succ,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,Y]
  ring

theorem reduce_deriv {n : ℕ} (c : Fin (n+1)→ℝ[X]) {t : ℝ} (hc : (c (Fin.last n)).eval t≠0) :
    HasDerivAt (fun t => apoly c t/(c (Fin.last n)).eval t)
      (apoly (reduceA c) t/((1+t^2)*((c (Fin.last n)).eval t)^2)) t := by
  convert! (apoly_deriv c t).div ((c (Fin.last n)).hasDerivAt t) hc using 1
  rw [eval_drift];field_simp <;> ring

theorem reduce_degree {n d : ℕ} (c : Fin (n+1)→ℝ[X]) (h : ∀i,(c i).natDegree≤d) (i : Fin n) :
    (reduceA c i).natDegree≤2*d+2 := by
  let k := c (Fin.last n)
  have hk : k.natDegree≤d := h _
  have bound (p q : ℝ[X]) (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
      (p*q.derivative).natDegree≤2*d := natDegree_mul_le.trans (by have := natDegree_derivative_le q;omega)
  have A : (k*(c i.castSucc).derivative-k.derivative*c i.castSucc).natDegree≤2*d := by
    rw [mul_comm k.derivative]
    apply (natDegree_sub_le _ _).trans
    exact max_le (bound _ _ hk (h _)) (bound _ _ (h _) hk)
  have B : denomPoly.natDegree≤2 := by simp [denomPoly]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    change denomPoly.natDegree+(k*(c i.castSucc).derivative-k.derivative*c i.castSucc).natDegree ≤ _
    omega
  apply natDegree_mul_le.trans
  have h1 : (k*C (i.val+1:ℝ)).natDegree≤d := natDegree_mul_le.trans (by simpa using hk)
  have h2 := h i.succ
  change (k*C (i.val+1:ℝ)).natDegree+(c i.succ).natDegree ≤ _
  omega
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
