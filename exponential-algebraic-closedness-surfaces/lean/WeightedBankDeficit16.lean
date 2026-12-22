module
public import WeightedExpandedBank16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

theorem scaled_deficit {T h k l c d:ℕ}(pd:0<d)(ht:h≤T)(bd:(T-h)*d^2≤c*T)
    (adj:k*d^2≤l*(d^2+1))(big:2*c≤d^2):
    T≤2*h ∧ (T*k-h*l)*d^2≤2*(c+1)*(h*l):=by
  have dd:0<d^2:=by positivity
  have eq:T-h+h=T:=Nat.sub_add_cancel ht
  have h2:2*(T-h)≤T:=by
    apply Nat.le_of_mul_le_mul_right (c:=d^2) ?_ dd
    calc 2*(T-h)*d^2=2*((T-h)*d^2):=by ring
         _ ≤ 2*(c*T):=Nat.mul_le_mul_left _ bd
         _ = T*(2*c):=by ring
         _ ≤ T*d^2:=Nat.mul_le_mul_left _ big
  have th:T≤2*h:=by omega
  refine ⟨th,?_⟩
  by_cases lo:T*k≤h*l
  · simp [Nat.sub_eq_zero_of_le lo]
  have reco:(T*k-h*l)+h*l=T*k:=Nat.sub_add_cancel (by omega)
  have lift:=Nat.mul_le_mul_left T adj
  have shift:=Nat.mul_le_mul_right l bd
  have main:(T*k-h*l)*d^2≤(c+1)*(T*l):=by
    nlinarith only [lift,shift,congrArg (fun i:ℕ=>i*d^2) reco,congrArg (fun i:ℕ=>i*d^2*l) eq]
  exact main.trans (by nlinarith only [Nat.mul_le_mul_right ((c+1)*l) th])
end EAC.ResultI.Weighted15.Wronskian16
end
