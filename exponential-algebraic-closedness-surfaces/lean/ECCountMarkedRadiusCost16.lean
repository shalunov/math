module
public import ECCountDeficitBudget16
public import StrictUniformDepthCharge16
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace EACJensen16
theorem prior_cost (β:ℝ)(bp:0≤β)(J:ℕ):∃c≥0,∀A:ℝ,1≤A→
    let S:=4*(exp (β*A))^3;let T:=2*S^2
    S≤exp (c*A) ∧T≤exp (c*A) ∧exp (-(c*A))≤Raw16.priorDiscRadius S J ∧
      exp (-(c*A))≤1/(2*S^(J+1)):=by
  let H:=4+3*β
  have hp:0≤H:=by dsimp [H];positivity
  let c:=256+(J+10)*H
  have cp:0≤c:=by dsimp [c];positivity
  refine ⟨c,cp,?_⟩;intro A al S T
  have ap:0≤A:=zero_le_one.trans al
  have sp:0<S:=by dsimp [S];positivity
  have su:S≤exp (H*A):=calc
    _≤exp (4*A)*(exp (β*A))^3:=mul_le_mul_of_nonneg_right (constant_cost 4 _ (by norm_num) al) (by positivity)
    _=exp (H*A):=by rw [←exp_nat_mul,←exp_add];dsimp [H];push_cast;congr 1;ring
  have bound (q:ℕ)(Q:ℝ)(Qp:0≤Q)(Qb:Q≤256)(qb:(q:ℝ)≤(J:ℝ)+10):Q*S^q≤exp (c*A):=calc
    _≤exp (Q*A)*(exp (H*A))^q:=mul_le_mul (constant_cost _ _ Qp al) (pow_le_pow_left₀ sp.le su q) (pow_nonneg sp.le q) (exp_pos _).le
    _=exp ((Q+q*H)*A):=by rw [←exp_nat_mul,←exp_add];congr 1;ring
    _≤_:=by apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ ap;dsimp [c];gcongr
  refine ⟨?_,bound 2 2 (by norm_num) (by norm_num) (by norm_num;linarith [Nat.cast_nonneg (α:=ℝ) J]),?_,?_⟩
  · simpa using bound 1 1 (by norm_num) (by norm_num) (by norm_num;linarith [Nat.cast_nonneg (α:=ℝ) J])
  · rw [Raw16.priorDiscRadius,exp_neg,one_div];exact inv_anti₀ (by positivity) (bound (J+10) 256 (by norm_num) le_rfl (by push_cast; rfl))
  · rw [exp_neg,one_div];exact inv_anti₀ (by positivity) (bound (J+1) 2 (by norm_num) (by norm_num) (by push_cast;linarith))
end EACJensen16
end
