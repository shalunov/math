module
public import SKLastDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι κ : Type} [MeasurableSpace P] [Fintype ι] [Fintype κ]
variable {μ : Measure P} [IsProbabilityMeasure μ]
variable {b d : P → ℝ} {F : ι → P → ℝ} {G : κ → P → ℝ}

variable {Q : Type} [MeasurableSpace Q] {ν : Measure Q} [IsProbabilityMeasure ν]

theorem reweight_int (h : Tame b) (f : P → ℝ) :
    (∫ p, f p ∂reweight μ b) = (∫ p, Real.exp (b p) * f p ∂μ)/expoZ μ b := by
  rw [reweight,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul h.1.exp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (expo_pos (μ:=μ) h).le),smul_eq_mul,div_eq_inv_mul]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem reweight_lift (μ : Measure P) (ν : Measure Q) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : Tame b) {v : P × Q → ℝ} (t : Tame v) :
    expoZ (reweight (μ.prod ν) (fun z => b z.1)) v =
      ∫ p, (∫ q, Real.exp (v (p,q)) ∂ν) ∂reweight μ b := by
  have a := pair_tame (r:=@Prod.fst P Q) h measurable_fst
  rw [expoZ,reweight_int a,reweight_int h,expoZ,expoZ,integral_fun_fst (fun p => Real.exp (b p)),
    probReal_univ,one_smul,integral_prod _ (tame_int (tame_mul (tame_exp a) (tame_exp t)))]
  simp_rw [integral_const_mul]

theorem lift_first_wick (μ : Measure P) (ν : Measure Q) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (b : P → ℝ) (F : ι → P → ℝ) :
    wickValue (μ.prod ν) (fun z => b z.1) (fun i z => F i z.1) = wickValue μ b F := by
  unfold wickValue gValue gLog expoZ
  apply integral_congr_ae
  filter_upwards with g
  change Real.log (∫ z, Real.exp (gScore b F 1 (renorm 1) g z.1) ∂μ.prod ν) = _
  rw [integral_fun_fst (fun p => Real.exp (gScore b F 1 (renorm 1) g p)),probReal_univ,one_smul]

-- REPORTS
end SK
end
end
#check SK.reweight_int
#print axioms SK.reweight_int
#check SK.reweight_lift
#print axioms SK.reweight_lift
#check SK.lift_first_wick
#print axioms SK.lift_first_wick
