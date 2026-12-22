module
public import WeightedShellTime15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15

def radialDilation (c:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1+c,Real.exp c*p.2)

theorem shell_time_rescale (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ]
    (inv:∀u,μ.map (timeTranslation u)=μ) (c:ℝ):
    μ.map (Prod.map id (Real.exp (-c)*·))=ENNReal.ofReal (Real.exp c) • μ:=by
  obtain eq:=time_invariant_product μ inv
  conv_lhs => rw [eq]
  rw [←Measure.map_prod_map _ _ measurable_id (measurable_const_mul _),Measure.map_id,
    Real.map_volume_mul_left (Real.exp_pos _).ne',abs_of_pos (inv_pos.mpr (Real.exp_pos _)),←Real.exp_neg,neg_neg,
    Measure.prod_smul_right,←eq]

/-- If Re(t) is invariant and the physical dilation has *total* measure
weight 1+β, the actual (s,Re(t)) pushforward has density c exp(β s). The
single lost power is proved from real Lebesgue scaling, not posited. -/
theorem affine_shell_density (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ] (β:ℝ)
    (inv:∀u,μ.map (timeTranslation u)=μ)
    (scale:∀c,μ.map (radialDilation c)=ENNReal.ofReal (Real.exp (-(1+β)*c)) • μ):
    ∃c:ℝ≥0,μ=(c:ℝ≥0∞) • (volume.withDensity (shellDensity β)):=by
  apply homogeneous_shell_density
  intro z
  let A:=Prod.map (id:ℝ→ℝ) (Real.exp (-z.1)*·)
  let D:=radialDilation z.1
  let T:=timeTranslation z.2
  have am:Measurable A:=by dsimp [A];fun_prop
  have dm:Measurable D:=by change Measurable (fun p:ℝ×ℝ=>(p.1+z.1,Real.exp z.1*p.2));fun_prop
  have tm:Measurable T:=by change Measurable (fun p:ℝ×ℝ=>(p.1,z.2+p.2));fun_prop
  have comb:(z+·)=T ∘ D ∘ A:=by
    funext x;apply Prod.ext
    · change z.1+x.1=x.1+z.1;ring
    · change z.2+x.2=z.2+Real.exp z.1*(Real.exp (-z.1)*x.2)
      rw [←mul_assoc,←Real.exp_add];simp
  rw [comb,←Measure.map_map tm (dm.comp am),←Measure.map_map dm am]
  change (((μ.map (Prod.map id (Real.exp (-z.1)*·))).map (radialDilation z.1)).map (timeTranslation z.2))=_
  rw [shell_time_rescale μ inv,Measure.map_smul _ (dm.aemeasurable (μ:=μ)),scale,Measure.map_smul _ (tm.aemeasurable (μ:=_ • μ)),Measure.map_smul _ (tm.aemeasurable (μ:=μ)),inv,smul_smul]
  congr 1
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  unfold shellDensity;congr 2;ring
end EAC.ResultI.Weighted15
end
