module
public import WeightedMeasureBank15
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

/-- Tests against all compactly supported continuous functions identify the
actual density almost everywhere, for any underlying measure. -/
theorem ae_zero_of_cc (μ:Measure (Vec n)) (F:Vec n→ℝ) (li:LocallyIntegrable F μ)
    (zero:∀h:C_c(Vec n,ℝ),(∫x,h x*F x ∂μ)=0):∀ᵐ x ∂μ,F x=0:=by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' li
  intro K ck
  obtain ⟨ρ,rs,rc,rr,ones⟩:=compact_plateau K ck
  have rcon:Continuous ρ:=Complex.continuous_re.comp rs.continuous
  let G:=fun x=>ρ x*F x
  have gi:Integrable G μ:=li.integrable_smul_left_of_hasCompactSupport rcon rc
  let h:=fun m=>thickenedIndicator (Fan.width_pos m) K
  let a:=fun (m:ℕ) (x:Vec n)=>(h m x:ℝ)
  have ac (m):Continuous (a m):=NNReal.continuous_coe.comp (h m).continuous
  have ht (m):HasCompactSupport (fun x=>a m x*ρ x):=rc.mul_left
  have e (m):(∫x,a m x*G x ∂μ)=0:=by
    let φ:C_c(Vec n,ℝ):=⟨⟨_,(ac m).mul rcon⟩,ht m⟩
    have zz:=zero φ;change (∫x,(a m x*ρ x)*F x ∂μ)=0 at zz;simpa only [G,mul_assoc] using zz
  have p:=thickenedIndicator_tendsto_indicator_closure Fan.width_pos Fan.width_lim K
  rw [ck.isClosed.closure_eq,tendsto_pi_nhds] at p
  have pt (x):Tendsto (fun m=>a m x*G x) atTop (𝓝 (K.indicator F x)):=by
    have l:=(NNReal.continuous_coe.continuousAt.tendsto.comp (p x)).mul_const (G x)
    by_cases hx:x∈K <;>simpa [a,h,Function.comp_def,hx,G,ones] using l
  have bd (m x):‖a m x*G x‖≤‖G x‖:=by
    rw [norm_mul,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _);exact_mod_cast thickenedIndicator_le_one (Fan.width_pos m) K x
  have l:=tendsto_integral_of_dominated_convergence (fun x=>‖G x‖) (fun m=>(ac m).aestronglyMeasurable.mul gi.aestronglyMeasurable) gi.norm (fun m=>ae_of_all _ (bd m)) (ae_of_all _ pt)
  rw [integral_indicator ck.measurableSet] at l
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr fun m=>(e m).symm)
end EAC.ResultI.Weighted15
end
