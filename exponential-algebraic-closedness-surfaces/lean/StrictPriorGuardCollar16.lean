module
public import StrictOldMarkNeighborhood16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
theorem guard_collar {I:Type}[Fintype I](f:I→E→ℂ)(x:E)(K:ℝ)(kp:1≤K)
    (upper:∀i,‖f i x‖≤K)(lower:K⁻¹≤‖∏i,f i x‖)
    (diff:∀i,∀u∈ball x K⁻¹,DifferentiableAt ℂ (f i) u ∧ ‖fderiv ℂ (f i) u‖≤K):
    let N:=Fintype.card I
    ∀y,dist y x≤1/(4*K^(N+2))→∀i,1/(2*K^(N+1))≤‖f i y‖:=by
  classical
  intro N y close i
  have pos:0<K:=zero_lt_one.trans_le kp
  have qpos:0<K^N:=pow_pos pos _
  have bound:(∏j∈(Finset.univ.erase i),‖f j x‖)≤K^N:=calc
    _≤∏_j∈(Finset.univ.erase i),K:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>upper j)
    _≤K^N:=by rw [Finset.prod_const];exact pow_le_pow_right₀ kp (Finset.card_le_univ _)
  rw [norm_prod,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at lower
  have low:K⁻¹≤‖f i x‖*K^N:=lower.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  have lb:1/K^(N+1)≤‖f i x‖:=by
    rw [pow_succ,←div_div,div_le_iff₀ pos];rw [div_le_iff₀ qpos]
    calc (1:ℝ)=K⁻¹*K:=by field_simp
         _≤(‖f i x‖*K^N)*K:=mul_le_mul_of_nonneg_right low pos.le
         _=_:=by ring
  have ht:K≤K^(N+2):=by simpa only [pow_one] using pow_le_pow_right₀ kp (show 1≤N+2 by omega)
  have yi:y∈ball x K⁻¹:=by
    apply mem_ball.mpr;apply close.trans_lt;rw [←one_div K];apply div_lt_div_of_pos_left zero_lt_one pos;linarith
  have d:dist (f i y) (f i x)≤K*dist y x:=by
    simpa only [dist_eq_norm] using (convex_ball x K⁻¹).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(diff i u hu).1) (fun u hu=>(diff i u hu).2) (mem_ball_self (inv_pos.mpr pos)) yi
  have shrink:K*dist y x≤1/(4*K^(N+1)):=by
    apply (mul_le_mul_of_nonneg_left close pos.le).trans
    rw [show N+2=N+1+1 from rfl,pow_succ];apply le_of_eq;field_simp
  have err:=norm_sub_norm_le (f i x) (f i y)
  rw [←dist_eq_norm,dist_comm] at err
  have eq:1/(2*K^(N+1))=2*(1/(4*K^(N+1))):=by field_simp;ring
  have eq':1/K^(N+1)=4*(1/(4*K^(N+1))):=by field_simp
  rw [eq'] at lb;rw [eq];linarith [show 0≤1/(4*K^(N+1)) by positivity]
end EACJensen16.OldGrowth
end
