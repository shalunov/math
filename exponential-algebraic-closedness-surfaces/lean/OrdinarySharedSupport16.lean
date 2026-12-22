module
public import OrdinarySharedTime16
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}
   {U:Ultrafilter ℕ}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
theorem GramBank.support_of_eventual (G:GramBank U C A R B)(late:(U:Filter ℕ)≤atTop)(s:Obs p)(Z:Set (Vec p))(zc:IsClosed Z)
    (van:∀K:Set (Vec p),IsCompact K→K⊆Zᶜ→∀ᶠε in 𝓝[>] (0:ℝ),measureRow C A R B ε (obsRow s) K=0):
    (G.ν s).support⊆Z:=by
  intro y sy;by_contra hy
  obtain ⟨K,kc,yi,sub⟩:=exists_compact_subset zc.isOpen_compl (show y∈Zᶜ from hy)
  obtain ⟨g,gs,nn,lo⟩:=compact_test_mass K Zᶜ kc zc.isOpen_compl sub
  have ev:=van (tsupport (g:Vec p→ℝ)) g.hasCompactSupport gs
  let f:=fun x=>(g x:ℂ)
  have fc:Continuous f:=Complex.continuous_ofReal.comp g.continuous
  have fk:HasCompactSupport f:=g.hasCompactSupport.comp_left Complex.ofReal_zero
  have at0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,Eventually.of_forall (fun _=>Real.exp_pos _)⟩
  have z:∀ᶠt:ℝ in atTop,(∫x,f x ∂measureRow C A R B (Real.exp (-t)) (obsRow s))=0:=by
    filter_upwards [at0.eventually ev] with t null
    apply integral_eq_zero_of_ae
    have hm:∀ᵐx ∂measureRow C A R B (Real.exp (-t)) (obsRow s),x∉tsupport (g:Vec p→ℝ):=ae_iff.mpr (by simpa using null)
    filter_upwards [hm] with x hx;simp [f,image_eq_zero_of_notMem_tsupport hx]
  have rise:Tendsto (fun k:ℕ=>(k:ℝ)+1) U atTop:=(tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop).mono_left late
  have lim0:=(complexMean_zero (tendsto_const_nhds.congr' (z.mono fun _ h=>h.symm))).comp rise
  have test:(∫x,f x ∂G.ν s)=0:=tendsto_nhds_unique (G.limits s f fc fk) lim0
  have re:(∫x,g x ∂G.ν s)=0:=by simpa only [f,integral_complex_ofReal,Complex.ofReal_eq_zero] using test
  have zero:G.ν s K=0:=by have :=lo (G.ν s) (G.locallyFinite s);rw [re,ENNReal.ofReal_zero] at this;exact bot_unique this
  exact (Measure.notMem_support_iff_exists.mpr ⟨K,mem_nhds_iff.mpr ⟨interior K,interior_subset,isOpen_interior,yi⟩,zero⟩) sy
theorem GramBank.mass_eq (G:GramBank U C A R B)(s:Obs p):G.μ.withDensity (fun x=>ENNReal.ofReal (G.D s x))=G.ν s:=by
  let m:=G.μ.withDensity (fun x=>ENNReal.ofReal (G.D s x))
  letI:=G.locallyFinite s
  haveI:IsFiniteMeasureOnCompacts m:=by
    constructor;intro K kc
    rw [show m K=∫⁻x in K,ENNReal.ofReal (G.D s x) ∂G.μ from withDensity_apply _ kc.measurableSet]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt ((G.localD s).integrableOn_isCompact kc).hasFiniteIntegral
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  change (∫x,g x ∂G.μ.withDensity (ENNReal.ofReal ∘ G.D s))=_
  rw [integral_withDensity_eq_integral_toReal_smul₀ (ENNReal.measurable_ofReal.comp_aemeasurable (G.localD s).aestronglyMeasurable.aemeasurable) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) g]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (G.positive s _),smul_eq_mul,G.evalReal]
end EAC.ResultI.StrictCone.Newton16
end
