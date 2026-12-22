module
public import StrictAngularFlat16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {X:Type*}[MeasurableSpace X]
def angularAmbient (μ:Measure X)(β:ℝ)(Z:X→ℝ×ℝ)(Y:X→ℝ)(S:Set ℝ):Measure X:=
  (μ.withDensity (fun x=>shellCellWeight β (Z x))).restrict (Y ⁻¹' S)
theorem ambient_ac (μ:Measure X)(β:ℝ)(Z:X→ℝ×ℝ)(Y:X→ℝ)(S:Set ℝ):angularAmbient μ β Z Y S≪μ:=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.trans (withDensity_absolutelyContinuous ..)
theorem angular_moment (μ:Measure X)(β:ℝ)(Z:X→ℝ×ℝ)(Y u:X→ℝ)(mz:Measurable Z)(my:Measurable Y)(um:AEMeasurable u μ)
    (S:Set ℝ)(ms:MeasurableSet S)
    (finite:(shellAngularMeasure (posMeasure μ u) β Z Y) S<∞):
    let α:=angularAmbient μ β Z Y S
    Integrable (fun x=>max (u x) 0) α ∧
      (shellAngularMeasure (posMeasure μ u) β Z Y).real S=(∫x,max (u x) 0 ∂α):=by
  intro α
  let f:=fun x=>ENNReal.ofReal (u x)
  let j:=fun x=>shellCellWeight β (Z x)
  have fm:AEMeasurable f μ:=ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable um
  have jm:AEMeasurable j μ:=((shell_cell_weight β).comp mz).aemeasurable
  have swap:(μ.withDensity f).withDensity j=(μ.withDensity j).withDensity f:=by rw [←withDensity_mul₀ fm jm,←withDensity_mul₀ jm fm,mul_comm]
  have identity:shellAngularMeasure (posMeasure μ u) β Z Y S=∫⁻x,f x ∂α:=by
    rw [shellAngularMeasure,Measure.map_apply my ms]
    change ((μ.withDensity f).withDensity j) (Y⁻¹' S)=_
    rw [swap,withDensity_apply _ (my ms)];rfl
  have fm':AEMeasurable f α:=fm.mono_ac (ambient_ac μ β Z Y S)
  have eq(x): (f x).toReal=max (u x) 0:=by
    by_cases h:0≤u x
    · simp [f,ENNReal.toReal_ofReal h,max_eq_left h]
    · simp [f,ENNReal.ofReal_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]
  have int:=integrable_toReal_of_lintegral_ne_top fm' (identity ▸ finite.ne)
  refine ⟨int.congr (ae_of_all _ eq),?_⟩
  change (shellAngularMeasure (posMeasure μ u) β Z Y S).toReal=_
  rw [identity,integral_eq_lintegral_of_nonneg_ae (ae_of_all α fun x=>le_max_right (u x) 0)
      ((um.mono_ac (ambient_ac μ β Z Y S)).max aemeasurable_const).aestronglyMeasurable]
  congr 1;apply lintegral_congr;intro x;by_cases h:0≤u x
  · simp [f,max_eq_left h]
  · simp [f,ENNReal.ofReal_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]
end EAC.ResultI.Weighted15.Shell16
end
