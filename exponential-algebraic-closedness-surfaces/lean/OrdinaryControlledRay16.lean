module
public import ECCountPhysicalReach16
public import StrictFeasibleLevel15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Asymptotics
namespace EAC.Tropical
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
/-- Positive scaling leaves the pre-existing metric displacement constant unchanged. -/
theorem controlled_scale (N:E→L[ℝ]F){S:Set E}{C:ℝ}(mv:controlled N C S){s:ℝ}(hs:0<s):
    controlled N C (scale s S):=by
  rintro _ ⟨x,hx,rfl⟩ h
  obtain ⟨y,hy,he,hd⟩ := mv x hx (s⁻¹ • h)
  refine ⟨s • y,⟨y,hy,rfl⟩,?_,?_⟩
  · rw [← smul_sub,map_smul,he,smul_inv_smul₀ hs.ne']
  · rw [← smul_sub,norm_smul]
    apply (mul_le_mul_of_nonneg_left hd (norm_nonneg s)).trans
    rw [mul_left_comm,← norm_smul,smul_inv_smul₀ hs.ne']

theorem controlled_level (N:E→L[ℝ]F) {S:Set E}(cl:IsClosed S){C:ℝ}(hC:0<C)(mv:controlled N C S)(r v:E)
    (ray:∀A:ℝ,0≤A→v+A • r∈S)
    (p : E → F) {A l D R : ℝ} (ha : 0 ≤ A) (hl : 0 < l)
    (center : ‖p (A • r)‖ ≤ D)
    (budget : l*‖v‖ + 2*C*(D + (‖N‖ + 1/(2*C))*(l*‖v‖)) ≤ R)
    (diff : ∀ x ∈ closedBall (A • r) R, DifferentiableAt ℝ p x)
    (err : ∀ x ∈ closedBall (A • r) R, ‖fderiv ℝ p x - N‖ ≤ 1/(2*C)) :
    ∃ y ∈ scale l S, ‖y-A • r‖ ≤ R ∧ p y = 0 := by
  let x := A • r
  let z := l • (v+(A/l) • r)
  have hz : z ∈ scale l S := ⟨_,ray _ (div_nonneg ha hl.le),rfl⟩
  have hd : ‖z-x‖ = l*‖v‖ := by
    unfold z x
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hl.ne',add_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hl]
  have hD := (norm_nonneg _).trans center
  have hsmall : l*‖v‖ ≤ R := le_trans (le_add_of_nonneg_right (by positivity)) budget
  have hx : x ∈ closedBall x R := mem_closedBall_self ((by positivity : 0 ≤ l*‖v‖).trans hsmall)
  have hzb : z ∈ closedBall x R := by rwa [mem_closedBall,dist_eq_norm,hd]
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le' diff err
    (convex_closedBall x R) hx hzb
  have hres : ‖p z‖ ≤ D + (‖N‖ + 1/(2*C))*(l*‖v‖) := by
    have h1 := dist_triangle (p z) (p x + N (z-x)) (0:F)
    simp only [dist_eq_norm] at h1
    rw [sub_zero,sub_zero,← sub_sub] at h1
    have h2 := norm_add_le (p x) (N (z-x))
    have h3 := N.le_opNorm (z-x)
    change ‖p x‖ ≤ D at center
    rw [hd] at ht h3
    linarith
  have hb : closedBall z (2*C*‖p z‖) ⊆ closedBall x R := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    apply (dist_triangle y z x).trans
    rw [dist_eq_norm z x,hd,add_comm]
    exact le_trans (add_le_add le_rfl
      (hy.trans (mul_le_mul_of_nonneg_left hres (by positivity)))) budget
  obtain ⟨y,hyg,hy,hpy⟩ := correct_zero N (scale_closed cl hl) hC (controlled_scale N mv hl) p hz
    (fun u hu => diff u (hb hu)) (fun u hu => err u (hb hu))
  exact ⟨y,hyg,by rw [← dist_eq_norm]; exact hb (by rwa [mem_closedBall,dist_eq_norm]),hpy⟩
end EAC.Tropical
namespace EAC.ResultI.Phase15
open Count.HP EAC.Tropical
variable {n:ℕ}{F:Type} [NormedAddCommGroup F][NormedSpace ℝ F]
def partial16 (g:ℝ×Space n→F) (z:ℝ×Space n):Space n→L[ℝ]F:=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ ℝ (Space n))
theorem bias16 (g:ℝ×Space n→F) (r:Space n) (cd:ContDiffAt ℝ 1 g (0,r)) (zero:g (0,r)=0):
    ∃D:ℝ,0<D ∧∀ᶠ R:ℝ in atTop,‖g (R⁻¹,r)‖≤D/R:=by
  have lin:DifferentiableAt ℝ (fun u:ℝ=>g (u,r)) 0:=
    (cd.differentiableAt one_ne_zero).comp 0 (differentiableAt_id.prodMk (differentiableAt_const r))
  obtain ⟨D,dp,ev⟩:=isBigO_iff'.mp lin.isBigO_sub
  refine ⟨D,dp,?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually ev,eventually_gt_atTop (0:ℝ)] with R bound rp
  simpa only [zero,sub_zero,Real.norm_eq_abs,abs_inv,abs_of_pos rp,div_eq_mul_inv] using bound
theorem variation16 (g:ℝ×Space n→F) (r:Space n) (cd:ContDiffAt ℝ 1 g (0,r)) {rad:ℝ→ℝ}
    (sm:Tendsto rad atTop (𝓝 0)) {e:ℝ} (ep:0<e):
    ∀ᶠ R:ℝ in atTop,∀x∈closedBall r (rad R),DifferentiableAt ℝ (fun v=>g (R⁻¹,v)) x ∧
      ‖fderiv ℝ (fun v=>g (R⁻¹,v)) x-partial16 g (0,r)‖≤e:=by
  let M:((ℝ×Space n)→L[ℝ]F)→L[ℝ](Space n→L[ℝ]F):=
    (ContinuousLinearMap.compL ℝ (Space n) (ℝ×Space n) (F)).flip (ContinuousLinearMap.inr ℝ ℝ (Space n))
  have ct:ContinuousAt (partial16 g) (0,r):=M.continuous.continuousAt.comp (f:=fderiv ℝ g) (cd.continuousAt_fderiv one_ne_zero)
  have dt:∀ᶠ z in 𝓝 ((0:ℝ),r),DifferentiableAt ℝ g z:=(cd.eventually (by norm_num)).mono fun _ e=>e.differentiableAt one_ne_zero
  obtain ⟨s,sp,mem⟩:=Metric.mem_nhds_iff.mp (dt.and (ct.tendsto.eventually (ball_mem_nhds _ ep)))
  filter_upwards [tendsto_inv_atTop_zero.eventually (Metric.ball_mem_nhds (0:ℝ) sp),sm.eventually_lt_const sp] with R ts rs x hx
  have hit:((R⁻¹,x):ℝ×Space n) ∈ ball (0,r) s:=by
    exact max_lt ts (lt_of_le_of_lt (mem_closedBall.mp hx) rs)
  obtain ⟨dh,close⟩:=mem hit
  have der:=dh.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) R⁻¹ x)
  refine ⟨der.differentiableAt,?_⟩
  change ‖fderiv ℝ (g ∘ Prod.mk R⁻¹) x - partial16 g (0,r)‖≤e
  rw [der.fderiv];change ‖partial16 g (R⁻¹,x)-partial16 g (0,r)‖≤e
  simpa only [dist_eq_norm] using close.le

theorem controlled_ray (S:Set (Space n))(F₀:ℝ×Space n→F)(r:Space n)
    (cd:ContDiffAt ℝ 1 F₀ (0,r))(zero:F₀ (0,r)=0)(M:ℕ)(mp:0<M)(cl:IsClosed S){C:ℝ}(cp:0<C)
    (mv:controlled (partial16 F₀ (0,r)) C S)(v:Space n)(ray:∀s:ℝ,0≤s→v+s • r∈S):
    ∃K:ℝ,0<K ∧∀ᶠ R:ℝ in atTop,∃y∈Tropical.scale (Real.log R/R^M) S,‖y-r‖≤width M K R ∧ F₀ (R⁻¹,y)=0:=by
  let N:=partial16 F₀ (0,r)
  obtain ⟨D,dp,err⟩:=bias16 F₀ r cd zero
  let L:ℝ:=‖v‖+2*C*((‖N‖+1/(2*C))*‖v‖)
  let K:ℝ:=1+L+2*C*D
  have Lp:0≤L:=by dsimp [L]; positivity
  have Kp:0<K:=by dsimp [K];positivity
  obtain deriv:=variation16 F₀ r cd (width_zero M mp K) (show 0<1/(2*C) by positivity)
  refine ⟨K,Kp,?_⟩
  filter_upwards [err,deriv,eventually_gt_atTop (1:ℝ)] with R bias df hr
  have rp:0<R:=zero_lt_one.trans hr
  let l:=Real.log R/R^M
  have lp:0<l:=div_pos (Real.log_pos hr) (pow_pos rp _)
  have bgt:l*‖v‖+2*C*(D/R+(‖N‖+1/(2*C))*(l*‖v‖))≤width M K R:=by
    have b1:2*C*D≤K:=by dsimp [K];linarith
    have b2:L≤K:=by dsimp [K];nlinarith [mul_nonneg cp.le dp.le]
    change _≤ K*(1/R + l)
    calc _ = (2*C*D)*(1/R)+L*l := by dsimp [L];ring
         _ ≤ K*(1/R)+K*l:=add_le_add (mul_le_mul_of_nonneg_right b1 (by positivity)) (mul_le_mul_of_nonneg_right b2 lp.le)
         _ = _ := by ring
  simpa only [one_smul] using controlled_level N cl cp mv r v ray (fun x=>F₀ (R⁻¹,x))
    (A:=1) zero_le_one lp (by simpa only [one_smul] using bias) bgt
    (fun x hx=>(df x (by simpa using hx)).1) (fun x hx=>(df x (by simpa using hx)).2)
end EAC.ResultI.Phase15
end
