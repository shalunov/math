module
public import WeightedAnalyticFlux16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- Exact logarithmic derivative of the local zero bank, on the untrimmed
coordinate disc and including its distinct zero multiplicities. -/
theorem local_log_bank {f:ℂ→ℂ}{c:ℂ}{R:ℝ}
    (an:AnalyticOnNhd ℂ f (closedBall c R))
    (non:∀z∈closedBall c R,meromorphicOrderAt f z≠⊤):
    ∃g:ℂ→ℂ,AnalyticOnNhd ℂ g (closedBall c R) ∧
      ∀ᵐ z ∂volume.restrict (ball c R),logDeriv f z=
        (∑a∈bank f c R,(orderAt f c R a:ℂ)/(z-a)) + g z:=by
  let S:=bank f c R
  let d:=orderAt f c R
  let P:ℂ→ℂ:=∏a∈S,(fun z:ℂ=>(z-a)^d a)
  let U:=closedBall c R
  obtain ⟨h,hh,hn,ff⟩:=an.meromorphicOn.extract_zeros_poles (fun z=>non z z.2) ((divisor f U).finiteSupport (isCompact_closedBall ..))
  have hpos:∀z∈U,h z≠0:=fun z m=>hn ⟨z,m⟩
  have prod:(∏ᶠ a:ℂ,((·-a)^divisor f U a : ℂ→ℂ)) = P:=by
    apply finprod_eq_prod_of_mulSupport_subset
    intro a ha
    change a∈((divisor f U).finiteSupport (isCompact_closedBall ..)).toFinset
    rw [Set.Finite.mem_toFinset]
    by_contra no
    have hz:divisor f U a=0:=not_not.mp no
    exact ha (by simp [hz])
  rw [prod] at ff
  have ff' : f =ᶠ[codiscreteWithin (ball c R)] P*h := ff.filter_mono (Filter.codiscreteWithin_mono ball_subset_closedBall)
  have ld:=logDeriv_congr_codiscreteWithin isOpen_ball ff'
  refine ⟨logDeriv h,fun z hz=>(hh z hz).deriv.div (hh z hz) (hpos z hz),?_⟩
  have ao:∀ᵐz ∂volume.restrict (ball c R),z∉(S:Set ℂ):=ae_iff.mpr (by simpa using S.finite_toSet.countable.measure_zero (volume.restrict (ball c R)))
  filter_upwards [ae_restrict_le_codiscreteWithin measurableSet_ball ld,ao,ae_restrict_mem measurableSet_ball] with z eql out zin
  have nz(a)(ha:a∈S):z-a≠0:=sub_ne_zero.mpr (fun eq=>out (eq ▸ ha))
  have da(a)(ha:a∈S):DifferentiableAt ℂ (fun z:ℂ=>(z-a)^d a) z:=(differentiableAt_id.sub_const a).zpow (Or.inl (nz a ha))
  have pa:P z≠0:=by simp only [P,Finset.prod_apply];exact Finset.prod_ne_zero_iff.mpr (fun a ha=>zpow_ne_zero _ (nz a ha))
  rw [eql,logDeriv_mul z pa (hpos z (ball_subset_closedBall zin)) (.finsetProd da) (hh z (ball_subset_closedBall zin)).differentiableAt]
  apply congrArg (· + logDeriv h z)
  change logDeriv (∏a∈S,fun z:ℂ=>(z-a)^d a) z = _
  rw [logDeriv_prod (f:=fun a (w:ℂ)=>(w-a)^d a) (x:=z) (fun a ha=>zpow_ne_zero _ (nz a ha)) da]
  apply Finset.sum_congr rfl
  intro a ha;rw [logDeriv_fun_zpow (f:=fun w:ℂ=>w-a) (x:=z) (by fun_prop)]
  simp [logDeriv_apply,d,div_eq_mul_inv]
end EAC.ResultI.Weighted15.Divisor16
end
