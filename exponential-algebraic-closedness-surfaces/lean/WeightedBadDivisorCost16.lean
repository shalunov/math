module
public import WeightedOldFluxSplit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem bad_divisor_cost:
    ∃K:ℝ,1≤K ∧ ∀{f g G:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ f U→AnalyticOnNhd ℂ g U→
    AnalyticOnNhd ℂ G U→(∀q∈U,f q=0→¬f=ᶠ[𝓝 q]0)→∀B:PatchBank f (regularCurve f U),
    ∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→tsupport χ⊆U→(∀p,0≤χ p)→∀c>0,∀(a J:ℝ),0≤J→
    (∀q∈regularCurve f U∩tsupport χ,|cap a (G q)|≤J)→
    let cut:=badCut χ c g;let E:=deep a G χ;let side:=depthRegion U g (Real.exp (-5/c))
    ENNReal.ofReal (2*Real.pi)*fullTestedMass f G (fun q=>if ‖g q‖≤Real.exp (-4/c) then ENNReal.ofReal (χ q) else 0) ≤
      ENNReal.ofReal K*(B.darg χ G E+B.darg cut G (E\side))+
      ENNReal.ofReal J * ∫⁻x,ENNReal.ofReal |curveLevi cut (B.point x) (B.vel x)| ∂B.paramVolume:=by
  obtain ⟨K,kp,bound⟩:=intrinsic_truncation
  refine ⟨K,kp,?_⟩;intro f g G U op af ag aG ac B χ sc hc su nn c cp a J j0 cap0 cut E side
  have d:=bad_cutoff sc hc nn su ag cp
  have supp:tsupport cut⊆U:=d.2.2.1.trans su
  let mass:=fullTestedMass f G (fun q=>ENNReal.ofReal (cut q))
  have fin:mass≠⊤:=(global_physical_pl op af aG ac B d.1 d.2.2.2.1 d.2.1 supp).2.2
  have prior:fullTestedMass f G (fun q=>if ‖g q‖≤Real.exp (-4/c) then ENNReal.ofReal (χ q) else 0)≤mass:=by
    unfold mass fullTestedMass;apply ENNReal.tsum_le_tsum;intro p;apply mul_le_mul_left
    dsimp only;split_ifs with h;exact le_of_eq (congrArg ENNReal.ofReal (d.2.2.2.2 p h).symm);exact bot_le
  let Q:=∫x,B.readL (capLevi a G cut) x ∂B.paramVolume
  have ci:ENNReal.ofReal |Q| ≤ ENNReal.ofReal J*∫⁻x,ENNReal.ofReal |curveLevi cut (B.point x) (B.vel x)| ∂B.paramVolume:=by
    rw [←Real.enorm_eq_ofReal_abs,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono_ae;filter_upwards [B.volume_mem] with x hx
    have reg:B.point x∈regularCurve f U:=B.total.subset (mem_iUnion.mpr ⟨x.1,hx.2⟩)
    change ‖cap a (G (B.point x))*curveLevi cut (B.point x) (B.vel x)‖ₑ≤_
    rw [Real.enorm_eq_ofReal_abs,abs_mul,←ENNReal.ofReal_mul j0]
    apply ENNReal.ofReal_le_ofReal
    by_cases sub:B.point x∈tsupport cut
    · exact mul_le_mul_of_nonneg_right (cap0 _ ⟨reg,d.2.2.1 sub⟩) (abs_nonneg _)
    · simp [levi_off sub]
  have pl:=bound op af aG ac B d.1 d.2.1 supp d.2.2.2.1 a
  have small:=deep_split op ag aG B sc hc su nn cp a
  have fee:ENNReal.ofReal |(2*Real.pi)*mass.toReal-Q| ≤ ENNReal.ofReal K*(B.darg χ G E+B.darg cut G (E\side)):=
    pl.trans (mul_le_mul_right small _)
  refine (mul_le_mul_right prior _).trans ?_
  rw [←ENNReal.ofReal_toReal fin,←ENNReal.ofReal_mul (by positivity)]
  have tr:2*Real.pi*mass.toReal≤|2*Real.pi*mass.toReal-Q|+|Q|:=by linarith [le_abs_self (2*Real.pi*mass.toReal-Q),le_abs_self Q]
  exact (ENNReal.ofReal_le_ofReal tr).trans ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans (add_le_add fee ci))
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
