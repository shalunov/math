module
public import WeightedAngularMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {X:Type*}[MeasurableSpace X]
theorem angular_finite (μ:Measure X) (β:ℝ) (Z:X→ℝ×ℝ) (Y:X→ℝ)
    (mz:Measurable Z)(my:Measurable Y)[IsFiniteMeasureOnCompacts (μ.map Z)]:
    IsFiniteMeasure (shellAngularMeasure μ β Z Y):=by
  constructor
  rw [shellAngularMeasure,Measure.map_apply my MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻x,shellCellWeight β (Z x) ∂μ)<∞
  rw [←lintegral_map (shell_cell_weight β) mz]
  rw [shellCellWeight,lintegral_indicator shell_cell_meas]
  obtain ⟨D,bd⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact shellCell).bddAbove_image
       (f:=fun p:ℝ×ℝ=>Real.exp (-β*p.1)) (by fun_prop)
  apply lt_of_le_of_lt (lintegral_mono_ae (g:=fun _=>ENNReal.ofReal D) ?_)
  · rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((isCompact_Icc.prod isCompact_Icc:IsCompact shellCell).measure_lt_top)
  · filter_upwards [ae_restrict_mem (μ:=μ.map Z) shell_cell_meas] with x hx
    exact ENNReal.ofReal_le_ofReal (bd (Set.mem_image_of_mem _ hx))
/-- Simultaneous factorization on all measurable angular and shell sets.
This includes signed tensor tests after Jordan decomposition. -/
theorem joint_law (μ:Measure X) (β:ℝ) (Z:X→ℝ×ℝ) (Y:X→ℝ)
    (mz:Measurable Z) (my:Measurable Y) [IsFiniteMeasureOnCompacts (μ.map Z)]
    (T D:ℝ→X→X) (mt:∀u,Measurable (T u)) (md:∀u,Measurable (D u))
    (it:∀u,μ.map (T u)=μ)
    (id:∀c,μ.map (D c)=ENNReal.ofReal (Real.exp (-(1+β)*c)) • μ)
    (ty:∀u x,Y (T u x)=Y x) (dy:∀u x,Y (D u x)=Y x)
    (tz:∀u x,Z (T u x)=timeTranslation u (Z x))
    (dz:∀c x,Z (D c x)=radialDilation c (Z x)):
    μ.map (fun x=>(Z x,Y x))=(volume.withDensity (shellDensity β)).prod (shellAngularMeasure μ β Z Y):=by
  let σ:=shellAngularMeasure μ β Z Y
  let ρ:Measure (ℝ×ℝ):=volume.withDensity (shellDensity β)
  letI :IsFiniteMeasure σ:=angular_finite μ β Z Y mz my
  letI :IsFiniteMeasureOnCompacts ρ:=finite_compacts_shellDensity volume β
  change μ.map (fun x=>(Z x,Y x))=ρ.prod σ
  symm;apply Measure.prod_eq;intro s t hs ht
  let ψ:=t.indicator (fun _:ℝ=>(1:ℝ≥0∞))
  have hψ:Measurable ψ:=measurable_const.indicator ht
  have B:=angular_bracket μ β Z Y mz my T D mt md it id ty dy tz dz ψ hψ
     ⟨1,fun y=>by by_cases h:y∈t <;> simp [ψ,h]⟩
  have p:ψ ∘ Y=(Y⁻¹' t).indicator (1:X→ℝ≥0∞):=by ext x;by_cases h:Y x∈t <;> simp [ψ,h]
  have val:(∫⁻y,ψ y ∂σ)=σ t:=by rw [show ψ=t.indicator (fun _=>1) from rfl,lintegral_indicator ht];simp
  change (μ.withDensity (ψ ∘ Y)).map Z=(∫⁻y,ψ y ∂σ) • ρ at B
  rw [p,withDensity_indicator_one (my ht),val] at B
  have E:((μ.restrict (Y ⁻¹' t)).map Z) s=(σ t • ρ) s:=congrArg (fun m:Measure (ℝ×ℝ)=>m s) B
  rw [Measure.map_apply mz hs,Measure.restrict_apply (mz hs),Measure.smul_apply,smul_eq_mul] at E
  rw [Measure.map_apply (mz.prodMk my) (hs.prod ht)]
  exact E.trans (mul_comm _ _)
end EAC.ResultI.Weighted15.Shell16
end
