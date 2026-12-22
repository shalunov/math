module
public import WeightedCollapsedBase15
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15

/-- A proper algebraic target has zero asymptotic normalized mass on
*simultaneously* shrinking strips and polynomial sublevel neighborhoods.
The relative rates may be arbitrary. -/
theorem thin_polynomial_vanishing {e:ℕ} (K:Finset (Fin e)) (R C:ℝ) (cp:0≤C)
    (p:MvPolynomial (Fin e) ℂ) (np:p≠0) (ε δ:ℕ→ℝ) (ep:∀i,0<ε i)
    (e0:Tendsto ε atTop (𝓝 0)) (d0:Tendsto δ atTop (𝓝 0)):
    Tendsto (fun i=>((ENNReal.ofReal (ε i))⁻¹)^K.card*
      volume (stripBox K R C (ε i) ∩ {x | ‖MvPolynomial.eval x p‖≤δ i})) atTop (𝓝 0):=by
  classical
  let S:=stripBox K R C 1
  let μ:Measure (Vec e):=volume.restrict S
  haveI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by
    rw [stripBox_volume _ _ cp];simp [stripBoxConst_ne_top])
  let U:ℕ→Set (Vec e):=fun i=>{x | ‖MvPolynomial.eval (thin K (ε i) x) p‖≤δ i}
  let A:ℕ→Vec e→ℝ≥0∞:=fun i=>(U i).indicator (fun _=>1)
  have tc (i:ℕ):Continuous (thin K (ε i)):=(continuous_thin K).comp (continuous_const.prodMk continuous_id)
  have um (i:ℕ):MeasurableSet (U i):=isClosed_le ((p.continuous_eval.comp (tc i)).norm) continuous_const |>.measurableSet
  have meas (i:ℕ):Measurable (A i):=measurable_const.indicator (um i)
  have bnd (i:ℕ):A i≤ᵐ[μ] (fun _=>1):=ae_of_all _ fun x=>by dsimp [A];by_cases h:x∈U i <;>simp [h]
  have point:∀ᵐ x ∂μ,Tendsto (fun i=>A i x) atTop (𝓝 (0:ℝ≥0∞)):=by
    filter_upwards [collapsed_generic K R C p np] with x hx
    have zz:Tendsto (fun i=>thin K (ε i) x) atTop (𝓝 (thin K 0 x)):=((continuous_thin K).continuousAt.tendsto.comp (e0.prodMk_nhds tendsto_const_nhds))
    have nz:=norm_pos_iff.mpr hx
    have hz:Tendsto (fun i=>‖MvPolynomial.eval (thin K (ε i) x) p‖) atTop (𝓝 ‖MvPolynomial.eval (thin K 0 x) p‖):=(p.continuous_eval.continuousAt.tendsto.comp zz).norm
    have lt:=Filter.Tendsto.eventually_lt d0 hz nz
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [lt] with i hi
    simp [A,U,not_le.mpr hi]
  have dct:=tendsto_lintegral_of_dominated_convergence (fun _:Vec e=>(1:ℝ≥0∞)) meas bnd (by simp [measure_ne_top]) point
  have ident (i:ℕ):(∫⁻x,A i x ∂μ)=((ENNReal.ofReal (ε i))⁻¹)^K.card*volume (stripBox K R C (ε i) ∩ {x | ‖MvPolynomial.eval x p‖≤δ i}):=by
    let T:={x:Vec e| ‖MvPolynomial.eval x p‖≤δ i}
    have tm:MeasurableSet T:=(isClosed_le p.continuous_eval.norm continuous_const).measurableSet
    rw [show (∫⁻x,A i x ∂μ)=μ (U i) by simp [A,lintegral_indicator (um i)]]
    change volume.restrict S (U i)=_
    rw [Measure.restrict_apply (um i),inter_comm]
    have pb:thin K (ε i) ⁻¹' (stripBox K R C (ε i) ∩ T)=S∩U i:=by rw [preimage_inter,thin_preimage_box _ _ _ (ep i)];rfl
    rw [←pb,←Measure.map_apply (tc i).measurable ((stripBox_meas ..).inter tm),thin_measure K (ep i),Measure.smul_apply,ENNReal.ofReal_inv_of_pos (ep i)]
    rfl
  simpa only [ident,lintegral_zero] using dct
end EAC.ResultI.Weighted15
end
