module
public import StrictPlaneInverseMinor16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Metric Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI
theorem frame_dist (j:Fin 2)(M N:Vec 2→L[ℂ]ℂ):‖linearFrame j M-linearFrame j N‖≤‖M-N‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z;apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i;fin_cases i
  · change ‖z (other j)-z (other j)‖≤_;simp;positivity
  · exact (M-N).le_opNorm z
/-- No Jacobian inverse is input: a single retained scalar partial lower bound and
upper estimates on the ordinary equation and its first two spatial derivatives suffice. -/
theorem graph_from_partial {g:Vec 2→ℂ}{x:Vec 2}(j:Fin 2)(K:ℝ)(kp:1≤K)
    (an:AnalyticOnNhd ℂ g (ball x K⁻¹))(bd:‖fderiv ℂ g x‖≤K)
    (minor:K⁻¹≤‖fderiv ℂ g x (axis2 j)‖)(hess:∀y∈ball x K⁻¹,‖fderiv ℂ (fderiv ℂ g) y‖≤K):
    let T:=2*K^2
    ∃h:ℂ→Vec 2,h 0=x ∧∀s∈ball (0:ℂ) (1/(16*T^3)),AnalyticAt ℂ h s ∧ h s∈ball x T⁻¹ ∧
       h s (other j)=s+x (other j) ∧ g (h s)=g x ∧ dist (h s) x≤(2*T)*‖s‖ ∧
       ∀ᶠy in 𝓝 (h s),g y=g x→h (y (other j)-x (other j))=y:=by
  intro T
  have pos:0<K:=zero_lt_one.trans_le kp
  have kt:K≤T:=by dsimp only [T];nlinarith [mul_le_mul_of_nonneg_left kp pos.le]
  have tp:1≤T:=kp.trans kt
  have sub:ball x T⁻¹⊆ball x K⁻¹:=ball_subset_ball ((inv_le_inv₀ (pos.trans_le kt) pos).mpr kt)
  let f:=freeFrame j g
  have cx:x∈ball x K⁻¹:=mem_ball_self (inv_pos.mpr pos)
  obtain ⟨U,uf,iv⟩:=norm_inverse_frame j _ K kp bd minor
  have anF:AnalyticOnNhd ℂ f (ball x T⁻¹):=fun y hy=>(frame_regular j (an y (sub hy))).1
  have der:fderiv ℂ f x=U.toContinuousLinearMap:=(frame_regular j (an x cx)).2.trans uf.symm
  have lip:∀y∈ball x T⁻¹,‖fderiv ℂ f y-fderiv ℂ f x‖≤T*dist y x:=by
    intro y hy
    rw [(frame_regular j (an y (sub hy))).2,(frame_regular j (an x cx)).2]
    apply (frame_dist ..).trans
    have e:‖fderiv ℂ g y-fderiv ℂ g x‖≤K*‖y-x‖:=
      (convex_ball x _).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(an z hz).fderiv.differentiableAt) hess cx (sub hy)
    rw [dist_eq_norm];exact e.trans (mul_le_mul_of_nonneg_right kt (norm_nonneg _))
  obtain ⟨h,h0,inside⟩:=quantitative_level (f:=f) (other j) (fun _=>rfl) U T tp anF der iv lip
  refine ⟨h,h0,?_⟩
  intro s hs;obtain ⟨ah,zoom,fr,leaf,dist,ret⟩:=inside s hs
  refine ⟨ah,zoom,fr,congrFun leaf 0,dist,?_⟩
  filter_upwards [ret] with y hy ge
  apply hy;funext i;fin_cases i;exact ge
end EACJensen16.Raw16
end
