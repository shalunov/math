module
public import WeightedAffineAbelian16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def frameJac (e:Frame):ℝ:=|LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)|
theorem signed_density (e:Frame){U:Set Plane}(op:IsOpen U)(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))
    (L:SurfaceDensity)(wt:AreaWeight L)(lm:Measurable (uncurry L))(fin:IntegrableOn (fun p=>L p (e (0,1))) U):
    let s:=fun z=>∫x,(B z).readL L x ∂(B z).paramVolume
    Integrable s ∧ (∫z,s z)=frameJac e*(∫p in U,L p (e (0,1))):=by
  intro s
  let m:=fun p=>L p (e (0,1))
  let N:SurfaceDensity:=fun p v=> -L p v
  let A:SurfaceDensity:=fun p v=> |L p v|
  let W (f:SurfaceDensity)(z:ℂ):=∫⁻x,ENNReal.ofReal ((B z).readL f x) ∂(B z).paramVolume
  let J:=ENNReal.ofReal (frameJac e)
  have nm:AreaWeight N:=fun x v t=>by simp only [N,wt x v t,mul_neg]
  have am:AreaWeight A:=fun x v t=>by simp only [A,wt x v t,abs_mul,abs_of_nonneg (sq_nonneg ‖t‖)]
  have hl:Measurable m:=lm.comp (measurable_id.prodMk measurable_const)
  have p:=integrated_density e op B L wt hl
  have n:=integrated_density e op B N nm hl.neg
  have a:=integrated_density e op B A am (continuous_abs.measurable.comp hl)
  change Measurable (W L) ∧ (∫⁻z,W L z)=J*∫⁻x in U,ENNReal.ofReal (m x) at p
  change Measurable (W N) ∧ (∫⁻z,W N z)=J*∫⁻x in U,ENNReal.ofReal (-m x) at n
  change Measurable (W A) ∧ (∫⁻z,W A z)=J*∫⁻x in U,ENNReal.ofReal |m x| at a
  have af:(∫⁻z,W A z)≠⊤:=by
    rw [a.2];apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    simpa only [m,Real.enorm_eq_ofReal_abs] using fin.hasFiniteIntegral.ne
  have pf:(∫⁻z,W L z)≠⊤:=ne_top_of_le_ne_top af (lintegral_mono fun z=>lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (le_abs_self ((B z).readL L x)))
  have nf:(∫⁻z,W N z)≠⊤:=ne_top_of_le_ne_top af (lintegral_mono fun z=>lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (neg_le_abs ((B z).readL L x)))
  have ds:s=ᵐ[volume]fun z=>(W L z).toReal-(W N z).toReal:=by
    filter_upwards [ae_lt_top a.1 af] with z zf
    have raw:Integrable ((B z).readL L) (B z).paramVolume:=⟨(B z).meas_physical lm,by simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs] using (show (∫⁻x,ENNReal.ofReal |(B z).readL L x| ∂(B z).paramVolume)<⊤ from zf)⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part raw
  have ip:=integrable_toReal_of_lintegral_ne_top p.1.aemeasurable pf
  have ineg:=integrable_toReal_of_lintegral_ne_top n.1.aemeasurable nf
  refine ⟨(ip.sub ineg).congr ds.symm,?_⟩
  rw [integral_congr_ae ds,integral_sub ip ineg,integral_toReal p.1.aemeasurable (ae_lt_top p.1 pf),
    integral_toReal n.1.aemeasurable (ae_lt_top n.1 nf),p.2,n.2,ENNReal.toReal_mul,ENNReal.toReal_mul,
    show J.toReal=frameJac e from ENNReal.toReal_ofReal (abs_nonneg _),←mul_sub,integral_eq_lintegral_pos_part_sub_lintegral_neg_part fin]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
