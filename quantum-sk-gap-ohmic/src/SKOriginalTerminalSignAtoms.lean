module
public import SKOriginalScalarTerminal
public import SKStrictScalarEndpoint

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Micro WardSpectral
open scoped NNReal ENNReal
namespace SK

/-- One of the two genuine zero-jump histories has positive normalized
    weight for every Γ≥0 and finite β. No weak limit is used. -/
theorem free_loop_sign_atom (Γ β : ℝ) (b : Bool) :
    0 < freeLoops 1 Γ β {p | timeMean β (0:Fin 1) p = if b then -1 else 1} := by
  let x : Cube 1 := fun _=>b
  let E : Set (History 1) := {p | timeMean β (0:Fin 1) p = if b then -1 else 1}
  let d : Cube 1 → ℝ := 0
  have hE : MeasurableSet E := measurableSet_eq_fun (mean_tame β (0:Fin 1)).1 measurable_const
  have hrec (w : Tape 1 0) : timeMean β (0:Fin 1) (record x 0 w) = if b then -1 else 1 := by
    have eq (t : ℝ) : spinPath (record x 0 w) (β*t)=x := rfl
    unfold timeMean spin
    simp_rw [eq]
    simp [x,s]
  have hE' : record x 0 ⁻¹' E = univ := Set.eq_univ_of_forall hrec
  have hbatch : batch d Γ β x 0 E = 1 := by
    rw [batch,Measure.map_apply (measurable_record x 0) hE,hE',withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    simp [d,baseTape,closedWeight,finish,dyWeight,stay]
    exact Measure.dirac_apply_of_mem (mem_univ _)
  have hle : batch d Γ β x 0 ≤ loopMass d Γ β :=
    (Measure.le_sum (batch d Γ β x) 0).trans (Measure.le_sum (fromStart d Γ β) x)
  have hm : 0<loopMass d Γ β E := zero_lt_one.trans_le (hbatch ▸ hle E)
  change 0<gibbsLoops d Γ β E
  rw [gibbsLoops,Measure.smul_apply,smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (partition_pos _ _))).ne' hm.ne')

/-- Actual terminal reweighting preserves positive mass of both
    constant spin signs. This gives strict |m|<1 at every finite bias,
    even when the transverse field is zero. -/
theorem printed_terminal_mean_strict {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) (T y : ℝ) : |printedTerminalMean Γ β X T y| < 1 := by
  let M := timeMean β (0:Fin 1)
  let A := localMark β X (n:=1)
  let μ := freeLoops 1 Γ β
  have hμ : IsProbabilityMeasure μ := free_prob hg hb 1
  let g := fun p=>y*M p+A p-(β^2*T)*(M p)^2/2
  let ν := μ.tilted g
  have hM : Measurable M := (mean_tame β (0:Fin 1)).1
  have hA : Measurable A := (local_tilt_tame β X 1).1
  have hcap (p) : |M p|≤1 := mean_abs β (0:Fin 1) p
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have hgInt : Integrable (fun p=>Real.exp (g p)) μ :=
    ScalarCascade.terminal_param_integrable hM hA hcap hB (β^2*T) y
  have hp : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hgInt
  have hac : μ ≪ ν := absolutelyContinuous_tilted hgInt
  have hνplus : 0<ν {p | M p=1} := pos_iff_ne_zero.mpr fun h=>
      (by simpa [μ,M] using free_loop_sign_atom Γ β false :
        0<μ {p | M p=1}).ne' (hac h)
  have hνminus : 0<ν {p | M p= -1} := pos_iff_ne_zero.mpr fun h=>
      (by simpa [μ,M] using free_loop_sign_atom Γ β true :
        0<μ {p | M p= -1}).ne' (hac h)
  have hInt : Integrable M ν := Integrable.of_bound hM.aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by simpa only [Real.norm_eq_abs] using hcap p)
  have hMean : (∫ p,M p ∂ν)=printedTerminalMean Γ β X T y := by
    change (∫ p,M p ∂μ.tilted g)=_
    unfold printedTerminalMean ScalarCascade.terminalMean ScalarCascade.terminalMoment
      ScalarCascade.terminalMass
    rw [integral_tilted]
    simp_rw [smul_eq_mul,div_mul_eq_mul_div,integral_div,pow_one]
    rfl
  have hPos : 0<(∫ p,1-M p ∂ν) := by
    apply (integral_pos_iff_support_of_nonneg_ae _ ((integrable_const 1).sub hInt)).mpr
    · refine hνminus.trans_le (measure_mono fun p hp=>?_ )
      change 1-M p ≠ 0
      change M p = -1 at hp
      rw [hp]
      norm_num
    · exact Eventually.of_forall fun p=>sub_nonneg.mpr (abs_le.mp (hcap p)).2
  have hNeg : 0<(∫ p,M p+1 ∂ν) := by
    apply (integral_pos_iff_support_of_nonneg_ae _ (hInt.add (integrable_const 1))).mpr
    · refine hνplus.trans_le (measure_mono fun p hp=>?_ )
      change M p+1 ≠ 0
      change M p = 1 at hp
      rw [hp]
      norm_num
    · exact Eventually.of_forall fun p=>by
        change 0≤M p+1
        linarith [(abs_le.mp (hcap p)).1]
  rw [integral_sub (integrable_const 1) hInt,integral_const,probReal_univ,one_smul,hMean] at hPos
  rw [integral_add hInt (integrable_const 1),integral_const,probReal_univ,one_smul,hMean] at hNeg
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- At terminal time one, any finite real terminal bias law has S(1)<1.
    This closes the strict boundary input in the scalar competitor
    proof for the actual loop law, without assuming a nondegenerate
    cavity bias distribution. -/
theorem printed_terminal_S_one {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (X : Kern)
    (η : Measure ℝ) [IsProbabilityMeasure η] :
    (∫ y, (printedTerminalMean Γ β X 1 y)^2 ∂η)<1 := by
  let f := printedTerminalMean Γ β X 1
  have hm : Continuous f := continuous_iff_continuousAt.mpr fun y => by
    have hμ := free_prob hg hb 1
    obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
    exact (ScalarCascade.terminal_mean_deriv (μ:=freeLoops 1 Γ β)
      (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
      (mean_abs β (0:Fin 1)) hB (β^2*1) y).continuousAt
  have hc (y : ℝ) : (f y)^2<1 := by
    have hA := printed_terminal_mean_strict hg hb X 1 y
    change |f y|<1 at hA
    rw [← sq_abs]
    nlinarith [mul_pos (sub_pos.mpr hA) (show 0<1+|f y| by positivity)]
  have hi : Integrable (fun y=>(f y)^2) η := Integrable.of_bound
    (hm.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (hc y).le)
  have h : 0<(∫ y,1-(f y)^2 ∂η) := by
    apply (integral_pos_iff_support_of_nonneg_ae _ ((integrable_const 1).sub hi)).mpr
    · change 0<η (Function.support (fun y=>1-(f y)^2))
      rw [show Function.support (fun y=>1-(f y)^2) = univ from
        Set.eq_univ_of_forall fun y=>(sub_pos.mpr (hc y)).ne', measure_univ]
      exact zero_lt_one
    · exact Eventually.of_forall fun y=>(sub_pos.mpr (hc y)).le
  rw [integral_sub (integrable_const 1) hi,integral_const,probReal_univ,one_smul] at h
  exact sub_pos.mp h

end SK
end
end
#print axioms SK.free_loop_sign_atom
#print axioms SK.printed_terminal_mean_strict
#print axioms SK.printed_terminal_S_one
