module
public import WeightedAmbientDensity16
public import WeightedCurvePatchBank16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def surfaceIntegrand (L:SurfaceDensity)(φ:ℂ→PhysPlane)(z:ℂ):ℝ≥0∞:=ENNReal.ofReal (L (φ z) (deriv φ z))
def PatchBank.action {F:PhysPlane→ℂ}{S:Set PhysPlane}(B:PatchBank F S)(L:SurfaceDensity)(W:Set PhysPlane):ℝ≥0∞:=
  ∑'i,∫⁻z in B.piece i ∩ (B.C i).φ ⁻¹' W,surfaceIntegrand L (B.C i).φ z
theorem meas_part {φ:ℂ→PhysPlane}{T:Set ℂ}(ms:MeasurableSet T)(an:ContinuousOn φ T)
    {P:Set PhysPlane}(mp:MeasurableSet P):MeasurableSet (T∩φ ⁻¹' P):=by
  let h:=T.piecewise φ (fun _=>0)
  have m:Measurable h:=an.measurable_piecewise continuousOn_const ms
  have eq:T∩φ ⁻¹' P=T∩h ⁻¹' P:=by ext t;apply and_congr_right;intro mt;simp [h,mt]
  rw [eq];exact ms.inter (m mp)
theorem CurvePatch.transfer {F:PhysPlane→ℂ}(C:CurvePatch F){φ:ℂ→PhysPlane}{T:Set ℂ}
    (ms:MeasurableSet T)(an:AnalyticOnNhd ℂ φ T)(inj:InjOn φ T)
    (into:MapsTo φ T C.O)(roots:∀t∈T,∀ᶠu in 𝓝 t,F (φ u)=0)
    (L:SurfaceDensity)(wl:AreaWeight L):
    (∫⁻z in (C.τ∘φ) '' T,surfaceIntegrand L C.φ z)=∫⁻z in T,surfaceIntegrand L φ z:=by
  let h:=C.τ∘φ
  have a(t)(tm:t∈T):AnalyticAt ℂ h t:=(C.τa _ (into tm)).comp (an t tm)
  have ae(t)(tm:t∈T):C.φ∘h =ᶠ[𝓝 t] φ:=by
    filter_upwards [(an t tm).continuousAt.eventually (C.oo.mem_nhds (into tm)),roots t tm] with u um root
    exact C.back _ um root
  have injH:InjOn h T:=by intro x xm y ym eq;apply inj xm ym;exact (ae x xm).eq_of_nhds.symm.trans ((congrArg C.φ eq).trans (ae y ym).eq_of_nhds)
  have d(t)(tm:t∈T):HasFDerivWithinAt h (fderiv ℝ h t) T t:=(a t tm).differentiableAt.restrictScalars ℝ|>.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ms d injH]
  apply setLIntegral_congr_fun ms
  intro z zm
  have act:=C.φa (h z) (C.lands (into zm))
  have de:deriv φ z=deriv h z • deriv C.φ (h z):=by rw [←(ae z zm).deriv_eq,deriv.scomp z act.differentiableAt (a z zm).differentiableAt]
  change ENNReal.ofReal |(fderiv ℝ h z).det| * surfaceIntegrand L C.φ (h z)=surfaceIntegrand L φ z
  rw [normalized_jac (a z zm).differentiableAt,surfaceIntegrand,surfaceIntegrand,←ENNReal.ofReal_mul (sq_nonneg _),de,wl,←(ae z zm).eq_of_nhds];rfl
theorem PatchBank.chart_action {F:PhysPlane→ℂ}{S:Set PhysPlane}(B:PatchBank F S){φ:ℂ→PhysPlane}{T:Set ℂ}
    (ms:MeasurableSet T)(an:AnalyticOnNhd ℂ φ T)(inj:InjOn φ T)(hits:MapsTo φ T S)
    (roots:∀t∈T,∀ᶠu in 𝓝 t,F (φ u)=0)(L:SurfaceDensity)(wt:AreaWeight L):
    B.action L (φ '' T)=∫⁻z in T,surfaceIntegrand L φ z:=by
  let J(i):=T∩φ ⁻¹' B.P i
  have m(i):MeasurableSet (J i):=meas_part ms an.continuousOn (B.measurable i)
  have sub(i):J i⊆T:=inter_subset_left
  have dis:Pairwise (Disjoint on J):=by intro i j ne;exact (Disjoint.preimage φ (B.sep ne)).mono inter_subset_right inter_subset_right
  have cov:⋃i,J i=T:=by
    apply Subset.antisymm (iUnion_subset sub);intro t tm
    have s:=hits tm;rw [←B.total] at s;obtain ⟨i,im⟩:=mem_iUnion.mp s;exact mem_iUnion.mpr ⟨i,tm,im⟩
  unfold PatchBank.action
  conv_rhs => rw [←cov,lintegral_iUnion m dis]
  apply tsum_congr;intro i
  have into:MapsTo φ (J i) (B.C i).O:=fun _ tm=>B.sub _ tm.2
  have e:((B.C i).τ∘φ) '' J i=B.piece i∩(B.C i).φ ⁻¹' (φ '' T):=by
    apply Subset.antisymm
    · rintro _ ⟨x,xm,rfl⟩
      have eq:=(B.C i).back (φ x) (into xm) ((roots x xm.1).self_of_nhds)
      exact ⟨⟨(B.C i).lands (into xm),by simpa [comp_apply,eq] using xm.2⟩,by change (B.C i).φ ((B.C i).τ (φ x))∈φ '' T;rw [eq];exact mem_image_of_mem φ xm.1⟩
    · rintro z ⟨zm,x,xt,hit⟩
      have eq: (B.C i).τ (φ x)=z:=by rw [hit];exact ((B.C i).reads z zm.1).2
      exact ⟨x,⟨xt,by change φ x∈B.P i;rw [hit];exact zm.2⟩,eq⟩
  rw [←e]
  exact (B.C i).transfer (m i) (an.mono (sub i)) (inj.mono (sub i)) into (fun t tm=>roots t tm.1) L wt
end EAC.ResultI.Weighted15.Divisor16
end
