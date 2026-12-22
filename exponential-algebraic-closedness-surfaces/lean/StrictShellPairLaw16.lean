module
public import StrictShellTensor16
public import WeightedAngularFlux15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {X:Type*}[MeasurableSpace X]
def PairLaw (μ:Measure X)(Z:X→ℝ×ℝ)(Y u:X→ℝ)(β:ℝ)(A:(ℝ→ℝ)→ℝ):Prop:=
  ∀(χ η g:ℝ→ℝ),Continuous χ→Continuous η→Continuous g→HasCompactSupport χ→HasCompactSupport η→HasCompactSupport g→
    Integrable (fun x=>tensor Z Y χ η g x*u x) μ ∧
    (∫x,tensor Z Y χ η g x*u x ∂μ)=radialInt β χ*(∫b,η b)*A g
def posMeasure (μ:Measure X)(u:X→ℝ):Measure X:=μ.withDensity (fun x=>ENNReal.ofReal (u x))
theorem pairLaw_positive (μ:Measure X)(σ:Measure ℝ)[IsFiniteMeasure σ](Z:X→ℝ×ℝ)(Y u:X→ℝ)(β:ℝ)
    (mz:Measurable Z)(my:Measurable Y)(mu:AEMeasurable u μ)(pos:∀ᵐx ∂μ,0≤u x)
    (joint:(posMeasure μ u).map (fun x=>(Z x,Y x))=(volume.withDensity (shellDensity β)).prod σ):
    PairLaw μ Z Y u β (fun g=>∫y,g y ∂σ):=by
  intro χ η g cs es gs cc ec gc
  let H:=tensor Z Y χ η g
  let d:=fun x=>ENNReal.ofReal (u x)
  have dm:AEMeasurable d μ:=ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable mu
  have dt:∀ᵐx ∂μ,d x<∞:=ae_of_all _ fun _=>ENNReal.ofReal_lt_top
  have eq:(fun x=>(d x).toReal • H x)=ᵐ[μ] (fun x=>H x*u x):=
    pos.mono fun x px=>by simp [d,ENNReal.toReal_ofReal px,mul_comm]
  have th:=tensor_law (posMeasure μ u) σ β Z Y mz my joint χ η g cs es gs cc ec gc
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' dm dt).mp th.1).congr eq,?_⟩
  exact ((integral_congr_ae eq).symm.trans (integral_withDensity_eq_integral_toReal_smul₀ dm dt H).symm).trans th.2
theorem pairLaw_signed (μ:Measure X)(P N:Measure ℝ)[IsFiniteMeasure P][IsFiniteMeasure N](Z:X→ℝ×ℝ)(Y u:X→ℝ)(β:ℝ)
    (mz:Measurable Z)(my:Measurable Y)(mu:AEMeasurable u μ)
    (jp:(posMeasure μ u).map (fun x=>(Z x,Y x))=(volume.withDensity (shellDensity β)).prod P)
    (jn:(posMeasure μ (fun x=> -u x)).map (fun x=>(Z x,Y x))=(volume.withDensity (shellDensity β)).prod N):
    PairLaw μ Z Y u β (angularPair P N):=by
  let up:=fun x=>max (u x) 0
  let un:=fun x=>max (-u x) 0
  have de(x):up x-un x=u x:=by
    dsimp [up,un];rcases le_total 0 (u x) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have ph:posMeasure μ up=posMeasure μ u:=by 
    unfold posMeasure;congr 1;funext x;by_cases h:0≤u x
    · simp [up,max_eq_left h]
    · simp [up,max_eq_right (le_of_not_ge h),ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  have nh:posMeasure μ un=posMeasure μ (fun x=> -u x):=by
    unfold posMeasure;congr 1;funext x;by_cases h:0≤ -u x
    · simp [un,max_eq_left h]
    · simp [un,max_eq_right (le_of_not_ge h),ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  have pw:=pairLaw_positive μ P Z Y up β mz my (mu.max aemeasurable_const) (ae_of_all _ fun _=>le_max_right ..) (ph.symm ▸ jp)
  have nw:=pairLaw_positive μ N Z Y un β mz my (mu.neg.max aemeasurable_const) (ae_of_all _ fun _=>le_max_right ..) (nh.symm ▸ jn)
  intro χ η g cs es gs cc ec gc
  obtain ⟨pi,pe⟩:=pw χ η g cs es gs cc ec gc
  obtain ⟨ni,ne⟩:=nw χ η g cs es gs cc ec gc
  have eq: (fun x=>tensor Z Y χ η g x*u x)=(fun x=>tensor Z Y χ η g x*up x-tensor Z Y χ η g x*un x):=by
    funext x;rw [←mul_sub,de]
  rw [eq];exact ⟨pi.sub ni,by rw [integral_sub pi ni,pe,ne];simp only [angularPair];ring⟩
end EAC.ResultI.Weighted15.Shell16
end
