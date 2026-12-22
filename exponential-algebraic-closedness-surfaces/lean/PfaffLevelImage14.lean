module
public import PfaffRealLevel14
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
variable {f:E→F} {h:E→W} {x:E} {N:ℕ}
def LevelCoordinates.plot (A:LevelCoordinates N f x) (v:(fderiv ℝ f x).ker) : E :=
  A.back (A.toChart x+v.val)

theorem LevelCoordinates.p0 (A:LevelCoordinates N f x) : A.plot 0=x := by simpa [plot] using A.left.self_of_nhds
theorem LevelCoordinates.pSmooth (A:LevelCoordinates N f x) : ContDiffAt ℝ N A.plot 0 := by
  let sh (w:(fderiv ℝ f x).ker):=A.toChart x+(w:E)
  have sm:ContDiffAt ℝ N sh 0:=contDiffAt_const.add (fderiv ℝ f x).ker.subtypeL.contDiff.contDiffAt
  have eq:sh 0=A.toChart x:=by simp [sh]
  exact ((eq.symm ▸ A.backward_smooth : ContDiffAt ℝ N A.back (sh 0))).comp (0:(fderiv ℝ f x).ker) sm
theorem LevelCoordinates.pDiff (A:LevelCoordinates N f x) (hN:0<N) :
    HasFDerivAt A.plot (fderiv ℝ f x).ker.subtypeL 0 := by
  have h:=A.backward_smooth.differentiableAt (by exact_mod_cast hN.ne')
  have s : HasFDerivAt (fun z:(fderiv ℝ f x).ker=>A.toChart x+(z:E)) (fderiv ℝ f x).ker.subtypeL 0 :=
    (fderiv ℝ f x).ker.subtypeL.hasFDerivAt.const_add _
  have hh : HasFDerivAt A.back (ContinuousLinearMap.id ℝ E) (A.toChart x+((0:(fderiv ℝ f x).ker):E)) :=
    by simpa only [Submodule.coe_zero,add_zero,A.backward_id] using h.hasFDerivAt
  change HasFDerivAt (A.back ∘ fun z:(fderiv ℝ f x).ker=>A.toChart x+(z:E)) _ _
  simpa only [ContinuousLinearMap.id_comp] using hh.comp (f:=fun z:(fderiv ℝ f x).ker=>A.toChart x+(z:E)) 0 s

theorem LevelCoordinates.in_fibre (A:LevelCoordinates N f x) :
    ∀ᶠ z in 𝓝 (0:(fderiv ℝ f x).ker),f (A.plot z)=f x := by
  let sh (z:(fderiv ℝ f x).ker):=A.toChart x+(z:E)
  have sn:Tendsto sh (𝓝 0) (𝓝 (A.toChart x)) := by
    have h:Continuous sh:=continuous_const.add continuous_subtype_val
    simpa [sh] using (h.continuousAt (x:=(0:(fderiv ℝ f x).ker))).tendsto
  have pn:Tendsto A.plot (𝓝 0) (𝓝 x):=by simpa only [A.p0] using A.pSmooth.continuousAt.tendsto
  filter_upwards [sn.eventually A.right,pn.eventually A.fibre] with w right hit
  apply hit.mpr;change A.toChart (A.back (sh w))-A.toChart x∈_
  rw [right];simp [sh]

theorem LevelCoordinates.lift_near (A:LevelCoordinates N f x) {S:Set E}
    (good:∀ᶠ z in 𝓝 (0:(fderiv ℝ f x).ker),A.plot z∈S) : ∀ᶠ y in 𝓝 x,f y=f x→y∈S := by
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp good
  filter_upwards [A.left,A.fibre,A.forward_smooth.continuousAt.tendsto.eventually (ball_mem_nhds (A.toChart x) pr)] with y hy hr hy' hf
  let w:(fderiv ℝ f x).ker:=⟨A.toChart y-A.toChart x,hr.mp hf⟩
  have hw:w∈ball 0 r := by
    rw [mem_ball,dist_zero_right];change ‖A.toChart y-A.toChart x‖<r
    exact (dist_eq_norm (A.toChart y) (A.toChart x)) ▸ hy'
  have h:=sub hw
  have eq:A.plot w=y:=by change A.back (A.toChart x+(A.toChart y-A.toChart x))=y;rw [add_sub_cancel,hy]
  exact eq ▸ h

/-- An output annihilating the actual kernel is constant on a neighbourhood
within each level fibre.  There is no prior connectedness/tameness supposition. -/
theorem constant_on_level (A:LevelCoordinates N f x) (hN:0<N)
    (hf:ContDiffAt ℝ N f x) (hh:ContDiffAt ℝ N h x)
    (ker:∀ᶠ y in 𝓝 x,(fderiv ℝ f y).ker≤(fderiv ℝ h y).ker) :
    ∀ᶠ y in 𝓝 x,f y=f x→h y=h x := by
  have pos:(N:WithTop ℕ∞)≠0:=by exact_mod_cast hN.ne'
  let K:Submodule ℝ E:=(fderiv ℝ f x).ker
  have pn:Tendsto A.plot (𝓝 0) (𝓝 x):=by simpa only [A.p0] using A.pSmooth.continuousAt.tendsto
  have nil:(f∘A.plot)=ᶠ[𝓝 (0:K)] fun _=>f x:=A.in_fibre
  have all:∀ᶠ w in 𝓝 (0:K), HasFDerivAt (h∘A.plot) (0:K→L[ℝ] W) w := by
    filter_upwards [pn.eventually (hf.eventually (by simp)),pn.eventually (hh.eventually (by simp)),
      A.pSmooth.eventually (by simp),pn.eventually ker,nil.eventuallyEq_nhds] with w dF dH dG hk eq
    have dG':=(dG.differentiableAt pos).hasFDerivAt
    have a:=((dF.differentiableAt pos).hasFDerivAt.comp w dG').unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq eq)
    have b:=(dH.differentiableAt pos).hasFDerivAt.comp w dG'
    have e:(fderiv ℝ h (A.plot w)).comp (fderiv ℝ A.plot w)=0:=by
      ext z;exact hk (congrArg (fun T:K→L[ℝ] F=>T z) a)
    exact e ▸ b
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp all
  apply A.lift_near (S:={y|h y=h x})
  filter_upwards [ball_mem_nhds (0:K) pr] with w hw
  have eq:=(isOpen_ball (x:=(0:K)) (ε:=r)).is_const_of_fderiv_eq_zero (convex_ball (0:K) r).isPreconnected
    (fun z hz=>(sub hz).differentiableAt.differentiableWithinAt) (fun z hz=>(sub hz).fderiv) hw (mem_ball_self pr)
  simpa only [Function.comp_apply,A.p0] using eq

/-- Surjective relative derivative gives an actual open neighbourhood in the
projected fibre, even when the ambient primitive equations are redundant. -/
theorem open_on_level (A:LevelCoordinates N f x) (hN:0<N) (hh:ContDiffAt ℝ N h x)
    (onto:Function.Surjective ((fderiv ℝ h x).comp (fderiv ℝ f x).ker.subtypeL))
    {U:Set E} (hu:U∈𝓝 x) : h '' {y∈U|f y=f x} ∈𝓝 (h x) := by
  let K:Submodule ℝ E:=(fderiv ℝ f x).ker
  let B:K→L[ℝ] W:=(fderiv ℝ h x).comp K.subtypeL
  obtain ⟨s,inv⟩:=B.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let S:=s.toContinuousLinearMap
  let T:=h∘A.plot∘S
  have s0:S 0=0:=map_zero S
  have t0:T 0=h x:=by simp [T,S,A.p0]
  have dp:HasFDerivAt (A.plot∘S) (K.subtypeL.comp S) 0:= (s0.symm ▸ A.pDiff hN).comp 0 S.hasFDerivAt
  have ep:A.plot (S 0)=x:=s0 ▸ A.p0
  have dt:HasFDerivAt T (ContinuousLinearMap.id ℝ W) 0 := by
    have a:=(ep.symm ▸ (hh.differentiableAt (by exact_mod_cast hN.ne')).hasFDerivAt :
      HasFDerivAt h (fderiv ℝ h x) (A.plot (S 0))).comp 0 dp
    have same:(fderiv ℝ h x).comp (K.subtypeL.comp S)=ContinuousLinearMap.id ℝ W:=by
      ext z;exact congrArg (fun t:W→ₗ[ℝ] W=>t z) inv
    exact same ▸ a
  have sp:ContDiffAt ℝ N (A.plot∘S) 0:=(show ContDiffAt ℝ N A.plot (S (0:W)) from s0.symm ▸ A.pSmooth).comp (0:W) S.contDiff.contDiffAt
  have st:ContDiffAt ℝ N T 0:=(show ContDiffAt ℝ N h ((A.plot∘S) 0) from by change ContDiffAt ℝ N h (A.plot (S 0));rw [ep];exact hh).comp (0:W) sp
  obtain ⟨b,sb,lb,rb⟩:=Uniform.Trace14.inverse_finite hN st (dt.fderiv.symm ▸ Function.injective_id)
  have bn:Tendsto b (𝓝 (h x)) (𝓝 0):=by have eb:b (h x)=0:=t0 ▸ lb.self_of_nhds;simpa only [t0,eb] using sb.continuousAt.tendsto
  have sn:Tendsto S (𝓝 0) (𝓝 0):=by simpa only [s0] using (S.continuous.continuousAt (x:=0)).tendsto
  have pn:Tendsto A.plot (𝓝 0) (𝓝 x):=by simpa only [A.p0] using A.pSmooth.continuousAt.tendsto
  filter_upwards [t0 ▸ rb,bn.eventually (sn.eventually A.in_fibre),bn.eventually (sn.eventually (pn.eventually hu))] with z e fz uz
  exact ⟨A.plot (S (b z)),⟨uz,fz⟩,e⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
