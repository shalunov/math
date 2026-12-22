module
public import WeightedPriorRadius16
public import StrictOldMarkDerivatives16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Filter Metric Set Topology Real
open scoped Classical NNReal
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone
variable {d:ℕ}
theorem inverse_return {f g:Vec d→Vec d}{v:Vec d}(ag:AnalyticAt ℂ g v)(af:AnalyticAt ℂ f (g v))
    (right:∀ᶠz in 𝓝 v,f (g z)=z):∀ᶠy in 𝓝 (g v),g (f y)=y:=by
  have der:(fderiv ℂ f (g v)).comp (fderiv ℂ g v)=ContinuousLinearMap.id ℂ (Vec d):=by
    rw [←fderiv_comp v af.differentiableAt ag.differentiableAt]
    exact (show f∘g=ᶠ[𝓝 v]id from right).fderiv_eq.trans fderiv_id
  have inj:Function.Injective (fderiv ℂ g v):=by
    intro x y eq
    have e:=congrArg (fun L:Vec d→L[ℂ]Vec d=>L x) der
    have e':=congrArg (fun L:Vec d→L[ℂ]Vec d=>L y) der
    exact e.symm.trans ((congrArg (fderiv ℂ f (g v)) eq).trans e')
  obtain ⟨k,ak,left,ret⟩:=analytic_inverse_germ ag inj
  have kv:k (g v)=v:=left.self_of_nhds
  filter_upwards [ret,(kv ▸ ak.continuousAt.tendsto).eventually right] with y he hy
  rw [←he,hy,he]
theorem free_dist (x:Vec (d+1))(s t:ℂ):dist (freeLine x s) (freeLine x t)=dist s t:=by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr;intro i
    cases i using Fin.cases with | zero=>exact le_rfl | succ i=>simp [freeLine]
  · exact dist_le_pi_dist (freeLine x s) (freeLine x t) (0:Fin (d+1))
/-- For every point of the whole inner parameter disc, the chart describes
the FULL ambient zero-set germ, not merely an immersed path inside it. -/
theorem quantitative_level {f:Vec (d+1)→Vec (d+1)}{x:Vec (d+1)}(ix:Fin (d+1))
    (free:∀y,f y 0=y ix)(L:Vec (d+1)≃L[ℂ]Vec (d+1))(T:ℝ)(tp:1≤T)
    (an:AnalyticOnNhd ℂ f (ball x T⁻¹))(atx:fderiv ℂ f x=L.toContinuousLinearMap)
    (inv:‖L.symm.toContinuousLinearMap‖≤T)
    (lip:∀y∈ball x T⁻¹,‖fderiv ℂ f y-fderiv ℂ f x‖≤T*dist y x):
    ∃h:ℂ→Vec (d+1),h 0=x ∧∀s∈ball (0:ℂ) (1/(16*T^3)),
       AnalyticAt ℂ h s ∧ h s∈ball x T⁻¹ ∧ h s ix=s+x ix ∧ slice f x (h s) ∧
       dist (h s) x≤(2*T)*‖s‖ ∧ ∀ᶠy in 𝓝 (h s),slice f x y→h (y ix-x ix)=y:=by
  obtain ⟨g,gx,gr,gl⟩:=prior_radius L T tp an atx inv lip
  let l(s:ℂ):=freeLine (f x) (s+x ix)
  have lo:l 0=f x:=by change freeLine (f x) (0+x ix)=f x;rw [zero_add,←free x];exact free_center _
  have ld(s):dist (l s) (f x)=‖s‖:=by rw [←lo];change dist (freeLine (f x) (s+x ix)) (freeLine (f x) (0+x ix))=_;rw [free_dist,dist_add_right,dist_zero_right]
  have la(s):AnalyticAt ℂ l s:= (line_analytic _ _).comp (analyticAt_id.add analyticAt_const)
  refine ⟨g∘l,(congrArg g lo).trans gx,?_⟩
  intro s hs
  have rad:0<1/(16*T^3):=by have:0<T:=zero_lt_one.trans_le tp;positivity
  have ins:l s∈ball (f x) (1/(16*T^3)):=by rw [mem_ball,ld];simpa using hs
  obtain ⟨rt,m,ag⟩:=gr _ (ball_subset_closedBall ins)
  have eq:∀ᶠv in 𝓝 (l s),f (g v)=v:=Filter.mem_of_superset (isOpen_ball.mem_nhds ins) (fun v h=>(gr v (ball_subset_closedBall h)).1)
  refine ⟨ag.comp (la s),m,?_,?_,?_,?_⟩
  · change g (l s) ix=_;rw [←free (g (l s)),rt];rfl
  · change Fin.tail (f (g (l s)))=Fin.tail (f x);rw [rt];exact Fin.tail_cons ..
  · simpa only [Function.comp_apply,gx,ld] using gl _ (ball_subset_closedBall ins) _ (mem_closedBall_self rad.le)
  · filter_upwards [inverse_return ag (an _ m) eq] with y ret sl
    have eq:l (y ix-x ix)=f y:=by
      funext j;cases j using Fin.cases with
      | zero=>change (y ix-x ix+x ix)=f y 0;rw [sub_add_cancel,free]
      | succ i=>exact (congrFun sl i).symm
    change g (l _)=_;rw [eq,ret]
end EACJensen16.Raw16
end
