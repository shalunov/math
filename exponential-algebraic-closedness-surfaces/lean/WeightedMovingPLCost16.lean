module
public import WeightedTruncatedL1Cost16
public import WeightedCapEnvelope16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem moving_pl_cost :
    ∃K:ℝ,1≤K ∧ ∀{χ:Plane→ℝ}, ContDiff ℝ 2 χ→ HasCompactSupport χ→(∀p,0≤χ p)→
    ∃k:ℝ,0≤k ∧ ∀ {F G:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→tsupport χ⊆U→∀ B:PatchBank F (regularCurve F U),
    ∀(H:Plane→ℝ),Measurable H→∀{D L ε:ℝ},0<D→0≤L→0≤ε→∀{T E:Set Plane},
    MeasurableSet T→MeasurableSet E→tsupport χ⊆T→B.area T≠⊤→B.area E≠⊤→
    (∀p∈regularCurve F U∩T, |H p|≤L ∧ ‖G p‖≤Real.exp (D*(H p+ε)))→
    (∀p∈regularCurve F U∩T,p∉E→Real.exp (D*(H p-ε))≤‖G p‖)→
    ENNReal.ofReal |(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal/D-
      ∫x,H (B.point x)*curveLevi χ (B.point x) (B.vel x) ∂B.paramVolume|≤
    ENNReal.ofReal D⁻¹*(ENNReal.ofReal K*B.darg χ G (deep (-L*D) G χ))+
     (ENNReal.ofReal ((ε+D⁻¹)*k)*B.area T+ENNReal.ofReal ((2*L+ε+D⁻¹)*k)*B.area E):=by
  obtain ⟨K,kp,A⟩:=intrinsic_truncation
  refine ⟨K,kp,?_⟩;intro χ sc hc nn
  obtain ⟨k,k0,bound⟩:=spatial_levi_bound sc hc
  refine ⟨k,k0,?_⟩;intro F G U op af ag active sub B H mh D L ε dp lp ep T E tm em st tf ef upper lower
  let a:=-L*D
  let C:=B.readL (capLevi a G χ)
  let V(x:PatchBank.ParamSpace):=H (B.point x)*curveLevi χ (B.point x) (B.vel x)
  let W(x:PatchBank.ParamSpace):=C x/D-V x
  let M:ℝ:=(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal
  have tr:ENNReal.ofReal |M-∫x,C x ∂B.paramVolume|≤_:=A op af ag active B sc hc sub nn a
  have ic:Integrable C B.paramVolume:=(global_physical_cut op af ag active B sc hc sub a).1
  have iv:AEStronglyMeasurable V B.paramVolume:=B.meas_physical (L:=fun q v=>H q*curveLevi χ q v) ((mh.comp measurable_fst).mul (levi_meas sc))
  have mw:AEStronglyMeasurable W B.paramVolume:=(ic.div_const D).aestronglyMeasurable.sub iv
  let cost:=ENNReal.ofReal ((ε+D⁻¹)*k)*B.area T+ENNReal.ofReal ((2*L+ε+D⁻¹)*k)*B.area E
  have e:∀x,W x=(cap a (G (B.point x))/D-H (B.point x))*curveLevi χ (B.point x) (B.vel x):=by
    intro x;unfold W V C PatchBank.readL capLevi;ring
  have bd:(∫⁻x,ENNReal.ofReal |W x| ∂B.paramVolume)≤cost:=by
    simp_rw [e]
    unfold cost
    apply B.excess_bound em tm st k0 (d:=ε+D⁻¹) (γ:=2*L+ε+D⁻¹) (by positivity) (by positivity) bound (fun p=>cap a (G p)/D) H
    · intro p m o;exact (cap_envelope dp ep (upper p m).1 (upper p m).2).2 (lower p m o)
    · intro p m;exact (cap_envelope dp ep (upper p m).1 (upper p m).2).1
  have fin:cost<⊤:=by unfold cost;finiteness
  have iw:Integrable W B.paramVolume:=⟨mw,by simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs] using bd.trans_lt fin⟩
  have iv':Integrable V B.paramVolume:=((ic.div_const D).sub iw).congr (ae_of_all _ fun x=>by change C x/D-(C x/D-V x)=V x;ring)
  have vint:(∫x,W x ∂B.paramVolume)=(∫x,C x ∂B.paramVolume)/D-∫x,V x ∂B.paramVolume:=by
    rw [← integral_div,←integral_sub (ic.div_const D) iv']
  have z:ENNReal.ofReal |∫x,W x ∂B.paramVolume|≤cost:=by
    refine (ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=B.paramVolume) W)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal iw.abs (ae_of_all _ (fun _=>abs_nonneg _))];exact bd
  change ENNReal.ofReal |M/D-∫x,V x ∂B.paramVolume|≤_+cost
  have eq:M/D-(∫x,V x ∂B.paramVolume)=D⁻¹*(M-∫x,C x ∂B.paramVolume)+∫x,W x ∂B.paramVolume:=by rw [vint];ring
  rw [eq]
  calc _≤ENNReal.ofReal (|D⁻¹*(M-∫x,C x ∂B.paramVolume)|+|∫x,W x ∂B.paramVolume|):=
            ENNReal.ofReal_le_ofReal (abs_add_le ..)
       _≤_:=by rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),abs_mul,abs_of_pos (inv_pos.mpr dp),ENNReal.ofReal_mul (inv_nonneg.mpr dp.le)]
               exact add_le_add (mul_le_mul_right tr _) z
end EAC.ResultI.Weighted15.Divisor16
end
