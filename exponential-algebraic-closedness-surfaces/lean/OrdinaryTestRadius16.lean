module
public import OrdinaryTransversePencil16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16
variable {n d:ℕ}
def separated (z r:ℂ):Prop:=2*‖r‖≤‖z‖ ∨ 2*‖z‖≤‖r‖
theorem far_bounds (z r:ℂ) (far:separated z r):
    max ‖z‖ ‖r‖≤2*‖z-r‖ ∧ ‖z-r‖≤2*max ‖z‖ ‖r‖:=by
  constructor
  · rcases far with lo|hi
    · rw [max_eq_left (by linarith [norm_nonneg r]:‖r‖≤‖z‖)]
      linarith [norm_sub_norm_le z r]
    rw [max_eq_right (by linarith [norm_nonneg z]:‖z‖≤‖r‖)]
    linarith [norm_sub_norm_le r z,norm_sub_rev r z]
  linarith [norm_sub_le z r,le_max_left ‖z‖ ‖r‖,le_max_right ‖z‖ ‖r‖]
theorem test_radius (n:ℕ):∃K:ℝ,1≤K ∧ ∀y:Fin n→ℂ,∀z:ℂ,z≠0→(∀i,separated z (y i))→
    |Real.log ‖(bankPoly y).eval z‖-Real.log (height (bankPoly y) ‖z‖)|≤Real.log K:=by
  obtain ⟨A,a1,cmp⟩:=coeff_root_comparison n
  have ap:0<A:=zero_lt_one.trans_le a1
  have two:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  refine ⟨2^n*A,one_le_mul_of_one_le_of_one_le two a1,?_⟩
  intro y z nz far
  let M:=∏i,max ‖z‖ ‖y i‖
  let T:=‖(bankPoly y).eval z‖
  let H:=height (bankPoly y) ‖z‖
  have ev:T=∏i,‖z-y i‖:=by simp [T,bankPoly,eval_prod,norm_prod]
  have lo:M≤2^n*T:=by
    have h:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>le_max_of_le_left (norm_nonneg z)) (fun i _=>(far_bounds z (y i) (far i)).1)
    rw [ev];simpa only [M,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  have up:T≤2^n*M:=by
    have h:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>norm_nonneg (z-y i)) (fun i _=>(far_bounds z (y i) (far i)).2)
    rw [ev];simpa only [M,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  have pos:0<M:=Finset.prod_pos (fun i _=>(norm_pos_iff.mpr nz).trans_le (le_max_left ..))
  have tp:0<T:=pos_of_mul_pos_right (pos.trans_le lo) (by positivity)
  have hp:0<H:=bank_height_pos _ _ (norm_pos_iff.mpr nz)
  have ⟨l,u⟩:=cmp y ‖z‖ (norm_pos_iff.mpr nz)
  change M≤A*H at l;change H≤A*M at u
  have f:T≤(2^n*A)*H:=up.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left l (by positivity))
  have g:H≤(2^n*A)*T:=u.trans (by rw [mul_comm (2^n) A,mul_assoc];exact mul_le_mul_of_nonneg_left lo ap.le)
  have f':=Real.log_le_log tp f;have g':=Real.log_le_log hp g
  have kp:0<(2:ℝ)^n*A:=mul_pos (by positivity) ap
  rw [Real.log_mul kp.ne' hp.ne'] at f';rw [Real.log_mul kp.ne' tp.ne'] at g'
  change |Real.log T-Real.log H|≤_;exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gap_implies_separated {b δ s:ℝ} (bp:0<b) (margin:b*Real.log 2<δ) (z r:ℂ) (zn:z≠0)(rn:r≠0)
    (rad:b*Real.log ‖z‖=s) (gap:δ≤|b*Real.log ‖r‖-s|): separated z r:=by
  by_contra! no
  change ¬(_ ∨ _) at no
  obtain ⟨a,c⟩:=not_or.mp no
  have zpos:=norm_pos_iff.mpr zn;have rpos:=norm_pos_iff.mpr rn
  have h:=Real.log_lt_log zpos (lt_of_not_ge a);have k:=Real.log_lt_log rpos (lt_of_not_ge c)
  rw [Real.log_mul (by norm_num) rpos.ne'] at h
  rw [Real.log_mul (by norm_num) zpos.ne'] at k
  have bh:=mul_lt_mul_of_pos_left h bp;have bk:=mul_lt_mul_of_pos_left k bp
  apply gap.not_gt;apply abs_lt.mpr;constructor <;> linarith
end EAC.ResultI.StrictCone.Newton16
end
