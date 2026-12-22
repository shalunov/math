module
public import WeightedDensityTransport16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def posMeasure (μ:Measure (Vec n)) (f:Vec n→ℝ):Measure (Vec n):=μ.withDensity (fun x=>ENNReal.ofReal (f x))

theorem posMeasure_map (μ:Measure (Vec n)) (D:Vec n ≃ₜ Vec n) (f:Vec n→ℝ) (mf:Measurable f):
    (posMeasure μ f).map D=posMeasure (μ.map D) (f ∘ D.symm):=by
  ext1 s hs
  rw [Measure.map_apply D.continuous.measurable hs,posMeasure,withDensity_apply _ (D.continuous.measurable hs),
    posMeasure,withDensity_apply _ hs,setLIntegral_map (f:=fun x=>ENNReal.ofReal ((f ∘ D.symm) x)) hs (ENNReal.measurable_ofReal.comp (mf.comp D.symm.continuous.measurable)) D.continuous.measurable]
  simp

theorem posMeasure_rn (μ ρ:Measure (Vec n)) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ac:μ≪ρ) (f:Vec n→ℝ) (mf:Measurable f):
    posMeasure μ f=posMeasure ρ (fun x=>rnWeight μ ρ x*f x):=by
  unfold posMeasure
  conv_lhs =>rw [←Measure.withDensity_rnDeriv_eq μ ρ ac,←withDensity_mul (g:=fun x=>ENNReal.ofReal (f x)) _ (Measure.measurable_rnDeriv _ _) (ENNReal.measurable_ofReal.comp mf)]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top μ ρ] with x hx
  simp [rnWeight,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]

theorem posMeasure_const (μ:Measure (Vec n)) (f:Vec n→ℝ) (q:ℝ) (qp:0≤q):
    posMeasure μ (fun x=>q*f x)=ENNReal.ofReal q • posMeasure μ f:=by
  unfold posMeasure;simp only [ENNReal.ofReal_mul qp]
  exact withDensity_smul' _ _ ENNReal.ofReal_ne_top

/-- Pointwise real signed density covariance yields pushforward of BOTH Jordan
parts. The reference measure need not be invariant or even quasi-invariant. -/
theorem pos_transport (μ:Measure (Vec n)) [IsFiniteMeasure μ] (D:Vec n ≃ₜ Vec n)
    (f:Vec n→ℝ) (mf:Measurable f) (q:ℝ) (qp:0≤q)
    (cov:let ν:=μ.map D;let ρ:=μ+ν
         ∀ᵐ x ∂ρ,rnWeight ν ρ x*f (D.symm x)=q*(rnWeight μ ρ x*f x)):
    (posMeasure μ f).map D=ENNReal.ofReal q • posMeasure μ f ∧
    (posMeasure μ (-f)).map D=ENNReal.ofReal q • posMeasure μ (-f):=by
  let ν:=μ.map D
  let ρ:=μ+ν
  have a:μ≪ρ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have b:ν≪ρ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  haveI :IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure (μ.map D))
  haveI :IsFiniteMeasure ρ:=inferInstanceAs (IsFiniteMeasure (μ+ν))
  have gen (g:Vec n→ℝ) (mg:Measurable g)
      (cg:∀ᵐ x ∂ρ,rnWeight ν ρ x*g (D.symm x)=q*(rnWeight μ ρ x*g x)):
      (posMeasure μ g).map D=ENNReal.ofReal q •posMeasure μ g:=by
    rw [posMeasure_map _ _ _ mg,posMeasure_rn ν ρ b _ (mg.comp D.symm.continuous.measurable),
      posMeasure_rn μ ρ a _ mg,←posMeasure_const _ _ q qp]
    apply withDensity_congr_ae
    exact cg.mono fun x hx=>congrArg ENNReal.ofReal hx
  refine ⟨gen _ mf cov,gen _ mf.neg ?_⟩
  filter_upwards [cov] with x hx;simp only [Pi.neg_apply,mul_neg];exact congrArg Neg.neg hx
end EAC.ResultI.Weighted15
end
