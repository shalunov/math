module
public import StrictShellJoint16
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {X:Type*}[MeasurableSpace X]
def tensor (Z:X→ℝ×ℝ)(Y:X→ℝ)(χ η g:ℝ→ℝ)(x:X):ℝ:=χ (Z x).1*η (Z x).2*g (Y x)
def radialInt (β:ℝ)(χ:ℝ→ℝ):ℝ:=∫a,χ a*Real.exp (β*a)
theorem radial_product (β:ℝ)(χ η:ℝ→ℝ)(cs:Continuous χ)(es:Continuous η)(cc:HasCompactSupport χ)(ec:HasCompactSupport η):
    let ρ:Measure (ℝ×ℝ):=volume.withDensity (shellDensity β)
    Integrable (fun z:ℝ×ℝ=>χ z.1*η z.2) ρ ∧
      (∫z:ℝ×ℝ,χ z.1*η z.2 ∂ρ)=radialInt β χ*(∫b,η b):=by
  intro ρ
  let f:=fun x:ℝ=>χ x*Real.exp (β*x)
  have fi:Integrable f:= (cs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport cc.mul_right
  have ei:Integrable η:=es.integrable_of_hasCompactSupport ec
  have fin:∀ᵐz:ℝ×ℝ ∂volume,shellDensity β z<∞:=ae_of_all _ fun _=>ENNReal.ofReal_lt_top
  have eq (z:ℝ×ℝ):(shellDensity β z).toReal • (χ z.1 * η z.2)=f z.1*η z.2:=by
    simp only [shellDensity,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,f];ring
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' (shell_density_meas β).aemeasurable fin).2
    simp only [eq];rw [Measure.volume_eq_prod];exact fi.mul_prod ei
  · rw [show ρ=volume.withDensity (shellDensity β) from rfl,integral_withDensity_eq_integral_toReal_smul (shell_density_meas β) fin]
    simp only [eq];exact integral_prod_mul f η
/-- One canonical joint law evaluates every signed scalar compact tensor;
integrability is part of the conclusion so additive decompositions are valid. -/
theorem tensor_law (ν:Measure X)(σ:Measure ℝ)[IsFiniteMeasure σ](β:ℝ)(Z:X→ℝ×ℝ)(Y:X→ℝ)
    (mz:Measurable Z)(my:Measurable Y)
    (joint:ν.map (fun x=>(Z x,Y x))=(volume.withDensity (shellDensity β)).prod σ)
    (χ η g:ℝ→ℝ)(cs:Continuous χ)(es:Continuous η)(gs:Continuous g)
    (cc:HasCompactSupport χ)(ec:HasCompactSupport η)(gc:HasCompactSupport g):
    Integrable (tensor Z Y χ η g) ν ∧ (∫x,tensor Z Y χ η g x ∂ν)=radialInt β χ*(∫b,η b)*(∫y,g y ∂σ):=by
  let XZ:=fun x=>(Z x,Y x)
  let K:=fun p:(ℝ×ℝ)×ℝ=>χ p.1.1*η p.1.2*g p.2
  have kc:Continuous K:=((cs.comp (continuous_fst.comp continuous_fst)).mul (es.comp (continuous_snd.comp continuous_fst))).mul (gs.comp continuous_snd)
  have rp:=radial_product β χ η cs es cc ec
  have xm:Measurable XZ:=mz.prodMk my
  have gh:Integrable g σ:=gs.integrable_of_hasCompactSupport gc
  constructor
  · apply (integrable_map_measure (f:=XZ) (g:=K) kc.aestronglyMeasurable xm.aemeasurable).mp
    rw [show ν.map XZ=_ from joint];exact rp.1.mul_prod gh
  · change (∫x,K (XZ x) ∂ν)=_
    rw [←integral_map xm.aemeasurable kc.aestronglyMeasurable,show ν.map XZ=_ from joint]
    exact (integral_prod_mul (fun z:ℝ×ℝ=>χ z.1*η z.2) g).trans (congrArg (·*(∫y,g y ∂σ)) rp.2)
end EAC.ResultI.Weighted15.Shell16
end
