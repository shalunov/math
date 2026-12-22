module
public import WeightedAffineTail16
public import WeightedMovingPLCost16
@[expose] public section
noncomputable section
set_option maxHeartbeats 520000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def error (e:Frame){U:Set Plane}(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))
    (G:Plane→ℂ)(χ H:Plane→ℝ)(D:ℝ)(z:ℂ):ℝ :=
    (2*Real.pi)*(fullTestedMass (equation e z) G (fun p=>ENNReal.ofReal (χ p))).toReal/D-
      ∫x,H ((B z).point x)*curveLevi χ ((B z).point x) ((B z).vel x) ∂(B z).paramVolume
theorem integrated_pl_cost :
    ∃K:ℝ,1≤K ∧∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→(∀q,0≤χ q)→∃k:ℝ,0≤k ∧
    ∀(e:Frame){U T E:Set Plane},IsOpen U→MeasurableSet T→MeasurableSet E→tsupport χ⊆U→tsupport χ⊆T→
    ∀(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U)),
    (∫⁻z,(B z).area T)≠⊤→(∫⁻z,(B z).area E)≠⊤→∀{G:Plane→ℂ},AnalyticOnNhd ℂ G U→
    ∀(H:Plane→ℝ),Measurable H→∀{D L ε:ℝ},0<D→0≤L→0≤ε→deep (-L*D) G χ⊆E→
    (∀p∈U∩T,|H p|≤L ∧ ‖G p‖≤Real.exp (D*(H p+ε)))→
    (∀p∈U∩T,p∉E→Real.exp (D*(H p-ε))≤‖G p‖)→
    (∫⁻z,ENNReal.ofReal |error e B G χ H D z|)≤
      ENNReal.ofReal D⁻¹*(ENNReal.ofReal K*∫⁻z,(B z).darg χ G E)+
      (ENNReal.ofReal ((ε+D⁻¹)*k)*(∫⁻z,(B z).area T)+ENNReal.ofReal ((2*L+ε+D⁻¹)*k)*(∫⁻z,(B z).area E)):=by
  obtain ⟨K,kp,raw⟩:=moving_pl_cost
  refine ⟨K,kp,?_⟩;intro χ sc hc nn;obtain ⟨k,k0,est⟩:=raw sc hc nn
  refine ⟨k,k0,?_⟩;intro e U T E op tm em su st B tf ef G ag H hm D L ε dp lp ep inc ceil low
  let d:=ENNReal.ofReal D⁻¹;let k0':=ENNReal.ofReal K;let k1:=ENNReal.ofReal ((ε+D⁻¹)*k);let k2:=ENNReal.ofReal ((2*L+ε+D⁻¹)*k)
  let a(z:ℂ):=(B z).area T;let b(z:ℂ):=(B z).area E;let h(z:ℂ):=(B z).darg χ G E
  have ma:Measurable a:=(integrated_area e op tm B).1
  have mb:Measurable b:=(integrated_area e op em B).1
  have mh:Measurable h:=(integrated_darg e op em B sc (fun q m=>ag q (su m))).1
  have cost:(∫⁻z,ENNReal.ofReal |error e B G χ H D z|)≤∫⁻z,d*(k0'*h z)+(k1*a z+k2*b z):=by
    apply lintegral_mono_ae
    filter_upwards [ae_lt_top ma tf,ae_lt_top mb ef] with z atf bef
    have paid:=est op (fun q _=>analytic e z q) ag (fun q _ _=>aff_non e z q) su (B z) H hm dp lp ep tm em st atf.ne bef.ne
      (fun q m=>ceil q ⟨m.1.1,m.2⟩) (fun q m=>low q ⟨m.1.1,m.2⟩)
    refine paid.trans ?_
    exact add_le_add_left (mul_le_mul_right (mul_le_mul_right (measure_mono (μ:=(B z).darg χ G) inc) _) _) _
  have m₀:Measurable (fun z=>d*(k0'*h z)):=measurable_const.mul (measurable_const.mul mh)
  have m₁:Measurable (fun z=>k1*a z):=measurable_const.mul ma
  rw [lintegral_add_left m₀,lintegral_add_left m₁,lintegral_const_mul' _ _ (show d≠⊤ from ENNReal.ofReal_ne_top),
    lintegral_const_mul' _ _ (show k0'≠⊤ from ENNReal.ofReal_ne_top),lintegral_const_mul' _ _ (show k1≠⊤ from ENNReal.ofReal_ne_top),
    lintegral_const_mul' _ _ (show k2≠⊤ from ENNReal.ofReal_ne_top)] at cost
  exact cost
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
