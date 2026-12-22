module
public import WeightedShellVanishing15
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15

def shellDensity (β:ℝ) (p:ℝ×ℝ):ℝ≥0∞:=ENNReal.ofReal (Real.exp (β*p.1))

theorem shell_density_meas (β:ℝ):Measurable (shellDensity β):=by unfold shellDensity;fun_prop

theorem shell_density_cancel (β:ℝ) (x:ℝ×ℝ):shellDensity β x*shellDensity (-β) x=1:=by
  unfold shellDensity
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  simp

theorem translated_density (μ:Measure (ℝ×ℝ)) (z:ℝ×ℝ) (f:(ℝ×ℝ)→ℝ≥0∞) (hf:Measurable f):
    (μ.withDensity (fun x=>f (z+x))).map (z+·)=(μ.map (z+·)).withDensity f:=by
  have hm:Measurable (z+·):=measurable_const_add z
  ext1 s hs
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,setLIntegral_map hs hf hm]

theorem finite_compacts_shellDensity (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ] (β:ℝ):
    IsFiniteMeasureOnCompacts (μ.withDensity (shellDensity β)):=by
  constructor
  intro K hk
  obtain ⟨M,bd⟩:=hk.bddAbove_image (f:=fun x:ℝ×ℝ=>Real.exp (β*x.1)) (by fun_prop)
  rw [withDensity_apply _ hk.measurableSet]
  calc
    _ ≤ ∫⁻ _ in K,ENNReal.ofReal M ∂μ:= by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=μ) hk.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (bd (Set.mem_image_of_mem _ hx))
    _ < ∞:=by simp only [lintegral_const,Measure.restrict_apply_univ];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

/-- Classification of the actual two-dimensional shell pushforward: translation in
real t and radial scaling of exponent β force the exponential Lebesgue density.
The zero shell is allowed and gives coefficient zero. -/
theorem homogeneous_shell_density (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ] (β:ℝ)
    (trans:∀z:ℝ×ℝ,μ.map (z+·)=shellDensity (-β) z • μ):
    ∃c:ℝ≥0,μ=(c:ℝ≥0∞) • (volume.withDensity (shellDensity β)):=by
  let ν:=μ.withDensity (shellDensity (-β))
  letI :IsFiniteMeasureOnCompacts ν:=finite_compacts_shellDensity μ (-β)
  letI :ν.IsAddLeftInvariant:=by
    constructor
    intro z
    let f: (ℝ×ℝ)→ℝ≥0∞:=fun x=>shellDensity (-β) (x-z)
    have hf:Measurable f:=(shell_density_meas _).comp (measurable_id.sub measurable_const)
    have ch:(fun x=>f (z+x))=shellDensity (-β):=by funext x;dsimp [f];rw [add_sub_cancel_left]
    have fe:f=shellDensity β z • shellDensity (-β):=by
      funext x;change ENNReal.ofReal (Real.exp (-β*(x.1-z.1)))=ENNReal.ofReal (Real.exp (β*z.1))*ENNReal.ofReal (Real.exp (-β*x.1))
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add];congr 2;ring
    have tr:=translated_density μ z f hf
    rw [ch,trans z,fe,withDensity_smul_measure,withDensity_smul _ (shell_density_meas _),smul_smul,mul_comm (shellDensity (-β) z),shell_density_cancel,one_smul] at tr
    exact tr
  letI : (volume:Measure (ℝ×ℝ)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure (volume:Measure ℝ) (volume:Measure ℝ)
  obtain h:=Measure.isAddLeftInvariant_eq_smul ν (volume:Measure (ℝ×ℝ))
  let c:=Measure.addHaarScalarFactor ν (volume:Measure (ℝ×ℝ))
  refine ⟨c,?_⟩
  have h':ν=(c:ℝ≥0∞) • volume:=h
  have can:(shellDensity (-β))*(shellDensity β)=1:=by
    funext x;change shellDensity (-β) x*shellDensity β x=1;rw [mul_comm,shell_density_cancel]
  calc
    μ=ν.withDensity (shellDensity β):=by
      dsimp [ν];rw [←withDensity_mul μ (shell_density_meas _) (shell_density_meas _),can,withDensity_one]
    _= _:=by rw [h',withDensity_smul_measure]
end EAC.ResultI.Weighted15
end
