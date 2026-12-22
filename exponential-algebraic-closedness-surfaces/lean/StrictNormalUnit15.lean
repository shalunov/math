module
public import StrictDivisorChanges15
public import StrictAnalyticDivision16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {d : ℕ}

theorem divide_axis_at (f:Vec d→ℂ) (x:Vec d) (j:Fin d) (an:AnalyticAt ℂ f x) (hx:x j=0)
    (van:∀ᶠ z in 𝓝 x,z j=0→f z=0) :
    ∃u:Vec d→ℂ,AnalyticAt ℂ u x ∧ ∀ᶠ y in 𝓝 x,f y=y j*u y := by
  let pos (t:Vec d):=x+t
  let neg (y:Vec d):=y-x
  have pA : AnalyticAt ℂ pos 0 := analyticAt_const.add analyticAt_id
  have nA : AnalyticAt ℂ neg x := analyticAt_id.sub analyticAt_const
  have zp : pos 0=x := add_zero _
  have zn : neg x=0 := sub_self _
  have pg : AnalyticAt ℂ (f ∘ pos) 0 := (zp ▸ an).comp pA
  have tp : Tendsto pos (𝓝 0) (𝓝 x) := zp ▸ pA.continuousAt.tendsto
  obtain ⟨u,au,e⟩ := Toric16.Cauchy.divide_axis pg j (by
    filter_upwards [tp.eventually van] with t ht tj
    apply ht;simp [pos,hx,tj])
  refine ⟨u ∘ neg,(zn ▸ au).comp nA,?_⟩
  have tn : Tendsto neg (𝓝 x) (𝓝 0) := zn ▸ nA.continuousAt.tendsto
  filter_upwards [tn.eventually e] with y hy
  simpa [Function.comp_apply,pos,neg,hx] using hy

/-- The ratio between two local defining coordinates of a genuine
smooth divisor is a holomorphic unit on the entire overlap germ,
including points where other divisors meet it. -/
theorem normal_transition_unit (φ:Vec d→Vec d) (x:Vec d) (j k:Fin d) (an:AnalyticAt ℂ φ x)
    (s:Function.Surjective (fderiv ℂ φ x)) (same:∀ᶠ z in 𝓝 x,z j=0 ↔ φ z k=0) :
    ∃u:Vec d→ℂ, AnalyticAt ℂ u x ∧ u x≠0 ∧ ∀ᶠ z in 𝓝 x,φ z k=z j*u z := by
  let f:=fun z=>φ z k
  let p:=fun z:Vec d=>z j
  have af : AnalyticAt ℂ f x := (analyticAt_pi_iff.mp an) k
  have ap : AnalyticAt ℂ p x := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) j).analyticAt x
  by_cases hx:x j=0
  · obtain ⟨u,a,eq⟩:=divide_axis_at f x j af hx (same.mono fun _ h=>h.1)
    refine ⟨u,a,?_,eq⟩
    intro uz
    have hh := ((ap.differentiableAt.hasFDerivAt.mul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq eq).fderiv
    have H : fderiv ℂ f x=0 := by
      ext t
      simpa [p,hx,uz] using congrArg (fun L:Vec d→L[ℂ]ℂ=>L t) hh
    obtain ⟨v,hv⟩:=s (axis k)
    have proj := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) k).hasFDerivAt.comp x an.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ f x=_ at proj
    have eqv:=congrArg (fun L:Vec d→L[ℂ]ℂ=>L v) (H.symm.trans proj)
    simpa [hv,axis] using eqv
  · refine ⟨fun z=>f z/p z,af.fun_div ap hx, div_ne_zero (mt same.self_of_nhds.mpr hx) hx,?_⟩
    filter_upwards [ap.continuousAt.eventually_ne hx] with z nz
    change f z=p z*(f z/p z)
    field_simp [nz]

end EAC.ResultI.StrictCone.Atlas15
end
