module
public import WeightedQuantitativeInverse16
@[expose] public section
noncomputable section
open Filter Metric Set Topology Real
open scoped Classical NNReal
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone
variable {d:ℕ}
theorem prior_radius {f:Vec d→Vec d}{x:Vec d}(L:Vec d≃L[ℂ]Vec d)(T:ℝ)(tp:1≤T)
    (an:AnalyticOnNhd ℂ f (ball x T⁻¹))(atx:fderiv ℂ f x=L.toContinuousLinearMap)
    (inv:‖L.symm.toContinuousLinearMap‖≤T)
    (lip:∀y∈ball x T⁻¹,‖fderiv ℂ f y-fderiv ℂ f x‖≤T*dist y x):
    ∃g:Vec d→Vec d,g (f x)=x ∧(∀y∈closedBall (f x) (1/(16*T^3)),f (g y)=y ∧
      g y∈ball x T⁻¹ ∧AnalyticAt ℂ g y) ∧
      ∀u∈closedBall (f x) (1/(16*T^3)),∀v∈closedBall (f x) (1/(16*T^3)),dist (g u) (g v)≤(2*T)*dist u v:=by
  have pos:0<T:=zero_lt_one.trans_le tp
  by_cases ss:Subsingleton (Vec d)
  · letI:=ss;refine ⟨fun _=>x,rfl,fun y _=>⟨Subsingleton.elim ..,mem_ball_self (inv_pos.mpr pos),analyticAt_const⟩,?_⟩
    intro u hu v hv;simp [dist_eq_zero.mpr (Subsingleton.elim u v)]
  have LP:0<‖L.symm.toContinuousLinearMap‖:=by
    have ne:L.symm.toContinuousLinearMap≠0:=by
      intro z;apply ss;constructor;intro a b;apply L.symm.injective
      change L.symm.toContinuousLinearMap a=L.symm.toContinuousLinearMap b;rw [z];rfl
    exact norm_pos_iff.mpr ne
  let R:=1/(4*T^2)
  let r:=1/(8*T^2)
  let c:ℝ≥0:=⟨1/(4*T),by positivity⟩
  have Rpos:0<R:=by dsimp [R];positivity
  have rpos:0<r:=by dsimp [r];positivity
  have lt:r<R:=by dsimp [r,R];gcongr 1 <;> nlinarith [sq_pos_of_pos pos]
  have le:R≤T⁻¹:=by dsimp [R];rw [←one_div];gcongr 1;nlinarith [mul_nonneg (sub_nonneg.mpr tp) pos.le]
  have sub:ball x R⊆ball x T⁻¹:=ball_subset_ball le
  have ci:(c:ℝ)<‖L.symm.toContinuousLinearMap‖⁻¹:=by
    change 1/(4*T)<_;rw [←one_div];gcongr 1;linarith
  have gap:c<‖L.symm.toContinuousLinearMap‖₊⁻¹:=by exact_mod_cast ci
  have df:∀y∈ball x R,‖fderiv ℂ f y-L.toContinuousLinearMap‖≤c:=by
    intro y hy;rw [←atx];apply (lip y (sub hy)).trans
    calc T*dist y x≤T*R:=by gcongr;exact (mem_ball.mp hy).le
         _=(c:ℝ):=by change T*(1/(4*T^2))=1/(4*T);field_simp
  obtain ⟨g,gx,gt,gl⟩:=quantitative_inverse L rpos.le lt (an.mono sub) df gap
  let h:ℝ:=‖L.symm.toContinuousLinearMap‖⁻¹-(c:ℝ)
  have hl:1/(2*T)≤h:=by
    have iv:T⁻¹≤‖L.symm.toContinuousLinearMap‖⁻¹:=(inv_le_inv₀ pos LP).mpr inv
    change 1/(2*T)≤‖L.symm.toContinuousLinearMap‖⁻¹-1/(4*T);have :1/(2*T)+1/(4*T)≤T⁻¹:=by field_simp;linarith
    linarith
  have subball:closedBall (f x) (1/(16*T^3))⊆closedBall (f x) ((↑(‖L.symm.toContinuousLinearMap‖₊⁻¹-c):ℝ)*r):=by
    apply closedBall_subset_closedBall;rw [NNReal.coe_sub gap.le]
    calc 1/(16*T^3)=1/(2*T)*r:=by dsimp [r];field_simp;ring
         _≤_:=mul_le_mul_of_nonneg_right hl rpos.le
  refine ⟨g,gx,fun y hy=>⟨(gt y (subball hy)).1,sub (gt y (subball hy)).2.1,(gt y (subball hy)).2.2⟩,?_⟩
  intro u hu v hv;apply (gl u (subball hu) v (subball hv)).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg;rw [NNReal.coe_sub gap.le]
  change h⁻¹≤2*T
  have hpos:0<h:=(by positivity : 0<1/(2*T)).trans_le hl
  rw [←inv_inv (2*T),inv_le_inv₀ hpos (by positivity)];simpa only [one_div] using hl
end EACJensen16.Raw16
end
