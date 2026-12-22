module
public import ECCountPhaseDensity16
public import StrictJointAxisOrder15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
def directional (w:Vec d)(f:Vec d→ℂ):ℕ→Vec d→ℂ
  | 0=>f
  | k+1=>fun x=>fderiv ℂ (directional w f k) x w

theorem dir_analytic {f:Vec d→ℂ}{x:Vec d}(a:AnalyticAt ℂ f x)(w:Vec d)(k:ℕ):
    AnalyticAt ℂ (directional w f k) x:=by
  induction k with
  | zero=>exact a
  | succ k ih=>exact (ContinuousLinearMap.apply ℂ ℂ w).analyticAt _ |>.comp ih.fderiv

theorem dir_line (f:Vec d→ℂ)(x w:Vec d)(k:ℕ)(s:ℂ)(an:AnalyticAt ℂ f (x+s•w)):
    iteratedDeriv k (fun z:ℂ=>f (x+z•w)) s=directional w f k (x+s•w):=by
  induction k generalizing s with
  | zero=>simp [directional]
  | succ k ih=>
    let L(t:ℂ):=x+t•w
    have ld(t:ℂ):HasDerivAt L w t:=by simpa [L] using ((hasDerivAt_id t).smul_const w).const_add x
    have hb:∀ᶠt in 𝓝 s,AnalyticAt ℂ f (L t):=(ld s).continuousAt.tendsto.eventually an.eventually_analyticAt
    have eq:iteratedDeriv k (fun z:ℂ=>f (x+z•w)) =ᶠ[𝓝 s] (directional w f k ∘ L):=
      hb.mono fun t h=>ih t h
    rw [iteratedDeriv_succ,eq.deriv_eq]
    exact ((dir_analytic an w k).differentiableAt.hasFDerivAt.comp_hasDerivAt s (ld s)).deriv

/-- A fixed countable atlas of analytic derivative equations stratifies
the zero set of every nontrivial analytic germ, including its multiple
zeros. The direction bank is chosen before the function or the point. -/
theorem countable_hypersurface_tests (d:ℕ):∃v:ℕ→Vec d,∀(f:Vec d→ℂ)(x:Vec d),
    AnalyticAt ℂ f x→f x=0→¬(f=ᶠ[𝓝 x] fun _=>0)→
    ∃j k:ℕ,AnalyticAt ℂ (directional (v j) f k) x ∧directional (v j) f k x=0 ∧
          fderiv ℂ (directional (v j) f k) x (v j)≠0:=by
  obtain ⟨v,vd⟩:=TopologicalSpace.exists_dense_seq (Vec d)
  refine ⟨v,fun f x an zero live=>?_⟩
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
  have fr:∃ᶠz in 𝓝 x,f z≠0:=by
    intro no;apply live;exact no.mono (fun z hz=>not_not.mp hz)
  obtain ⟨b,fb,br⟩:=(fr.and_eventually (ball_mem_nhds x (by positivity :0<r/2))).exists
  have ct:ContinuousAt (fun w:Vec d=>x+w) (b-x):=continuousAt_const.add continuousAt_id
  have val:x+(b-x)=b:=by abel
  have fct:ContinuousAt (fun w:Vec d=>f (x+w)) (b-x):=(val ▸ inside (ball_subset_ball (by linarith) br)).continuousAt.comp ct
  have less:∀ᶠw in 𝓝 (b-x),x+w∈ball x (r/2):=ct.tendsto.eventually (isOpen_ball.mem_nhds (show x+(b-x)∈ball x (r/2) by rw [val];exact br))
  have nz:∀ᶠw in 𝓝 (b-x),f (x+w)≠0:=fct.eventually_ne (show f (x+(b-x))≠0 by rw [val];exact fb)
  obtain ⟨w,⟨hw,hf⟩,j,rfl⟩:=mem_closure_iff_nhds.mp (vd (b-x)) _ (less.and nz)
  let ℓ(t:ℂ):=x+t•v j
  have la(t:ℂ):AnalyticAt ℂ ℓ t:=analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have wn:‖v j‖<r/2:=by simpa [mem_ball,dist_eq_norm] using hw
  have ok(t:ℂ)(h:t∈ball 0 2):ℓ t∈ball x r:=by
    simp only [ℓ,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    nlinarith [mem_ball_zero_iff.mp h,norm_nonneg t,norm_nonneg (v j),
      mul_nonneg (show 0≤2-‖t‖ by linarith [mem_ball_zero_iff.mp h]) (norm_nonneg (v j))]
  let g:=f∘ℓ
  have hol:AnalyticOnNhd ℂ g (ball 0 2):=fun t h=>(inside (ok t h)).comp (la t)
  have o:(0:ℂ)∈ball 0 2:=mem_ball_self (by norm_num)
  have ag:=hol 0 o
  have nontop:analyticOrderAt g 0≠⊤:=by
    intro h
    have e:=hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball (0:ℂ) 2).isPreconnected o
      (analyticOrderAt_eq_top.mp h) (show (1:ℂ)∈ball 0 2 by simp)
    exact hf (by simpa [g,ℓ] using e)
  have der:= (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ag).mp (Nat.cast_analyticOrderNatAt nontop).symm
  generalize eq:analyticOrderNatAt g 0=k at der
  have tr(i:ℕ):iteratedDeriv i g 0=directional (v j) f i x:=by simpa [g,ℓ,Function.comp_def] using dir_line f x (v j) i 0 (by simpa using an)
  cases k with
  | zero=>exact (der.2 ((tr 0).trans zero)).elim
  | succ k=>exact ⟨j,k,dir_analytic an _ k,(tr k).symm.trans (der.1 _ (Nat.lt_succ_self k)),fun h=>der.2 ((tr (k+1)).trans h)⟩
end EAC.ResultI.Phase15
end

