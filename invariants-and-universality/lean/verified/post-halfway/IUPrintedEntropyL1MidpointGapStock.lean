module
public import IUPrintedEntropyL1ClosedHullStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open MeasureTheory Set Filter
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def entropyMidpoint (a b : EntropyL1 π) : EntropyL1 π :=
  (1/2:ℝ) • a+(1/2:ℝ) • b

omit [IsProbabilityMeasure π] in
theorem entropyMidpoint_read (a b : EntropyL1 π) :
    (entropyMidpoint π a b : X→ℝ) =ᵐ[π] fun x => (a x+b x)/2 := by
  filter_upwards [Lp.coeFn_add ((1/2:ℝ) • a) ((1/2:ℝ) • b),
    Lp.coeFn_smul (1/2:ℝ) a,Lp.coeFn_smul (1/2:ℝ) b] with x hx ha hb
  unfold entropyMidpoint
  rw [hx,Pi.add_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

omit [IsProbabilityMeasure π] in
theorem entropyMidpoint_mem {C : Set (EntropyL1 π)} (hC : Convex ℝ C)
    {a b : EntropyL1 π} (ha : a∈C) (hb : b∈C) : entropyMidpoint π a b ∈ C :=
  hC ha hb (by norm_num) (by norm_num) (by norm_num)

omit [IsProbabilityMeasure π] in
theorem entropyL1_absDiff_integrable (a b : EntropyL1 π) :
    Integrable (fun x => |a x-b x|) π :=
  ((L1.integrable_coeFn a).sub (L1.integrable_coeFn b)).abs

theorem entropyL1_sqDiff_integrable {a b : EntropyL1 π}
    (ha : a∈entropyUnitInterval π) (hb : b∈entropyUnitInterval π) :
    Integrable (fun x => (a x-b x)^2) π := by
  have hm : AEStronglyMeasurable (fun x => (a x-b x)^2) π := by
    exact (((Lp.aestronglyMeasurable a).aemeasurable.sub
      (Lp.aestronglyMeasurable b).aemeasurable).pow_const 2).aestronglyMeasurable
  apply Integrable.of_bound hm 1
  filter_upwards [(entropyUnitInterval_iff π a).mp ha,(entropyUnitInterval_iff π b).mp hb]
    with x hax hbx
  rw [Real.norm_eq_abs,abs_pow]
  have h : |a x-b x|≤1 := abs_le.mpr ⟨by linarith [hax.1,hbx.2],by linarith [hax.2,hbx.1]⟩
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)

theorem entropyL1_meanSquare_ge_distSq {a b : EntropyL1 π}
    (ha : a∈entropyUnitInterval π) (hb : b∈entropyUnitInterval π) :
    (dist a b)^2 ≤ ∫ x, (a x-b x)^2 ∂π := by
  let u := fun x => |a x-b x|
  let r := dist a b
  have hu : Integrable u π := entropyL1_absDiff_integrable π a b
  have hs : Integrable (fun x => u x ^ 2) π := by
    simpa only [u,sq_abs] using entropyL1_sqDiff_integrable π ha hb
  have hr : ∫ x, u x ∂π = r := (entropyL1_dist_eq π a b).symm
  have hn : 0 ≤ ∫ x, (u x ^ 2 - 2*r*u x)+r^2 ∂π := by
    apply integral_nonneg
    intro x
    change 0 ≤ u x^2-2*r*u x+r^2
    nlinarith [sq_nonneg (u x-r)]
  have hru : Integrable (fun x=>2*r*u x) π := hu.const_mul _
  have hAdd := integral_add (hs.sub hru) (integrable_const (μ:=π) (r^2))
  have hSub := integral_sub hs hru
  have hMul := integral_const_mul (μ:=π) (2*r) u
  simp only [Pi.sub_apply] at hAdd hSub
  rw [hAdd,hSub,hMul,hr,integral_const] at hn
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hn
  have hh : ∫ x, u x^2 ∂π = ∫ x, (a x-b x)^2 ∂π := by simp only [u,sq_abs]
  rw [hh] at hn
  nlinarith

theorem regularizedLogIntegral_midpointGap {ε : ℝ} (hε : 0<ε) (he : ε≤1)
    {a b : EntropyL1 π} (ha : a∈entropyUnitInterval π) (hb : b∈entropyUnitInterval π) :
    (dist a b)^2/16 ≤ regularizedLogIntegral π ε a + regularizedLogIntegral π ε b -
      2*regularizedLogIntegral π ε (entropyMidpoint π a b) := by
  have hm := entropyMidpoint_mem π (entropyUnitInterval_convex π) ha hb
  have haI := regularizedLogLoss_integrable π hε ha
  have hbI := regularizedLogLoss_integrable π hε hb
  have hmI := regularizedLogLoss_integrable π hε hm
  have hSq := entropyL1_sqDiff_integrable π ha hb
  have hpt : ∀ᵐ x ∂π, (a x-b x)^2/16 ≤ regularizedLogLoss ε (a x)+regularizedLogLoss ε (b x) -
      2*regularizedLogLoss ε (entropyMidpoint π a b x) := by
    filter_upwards [(entropyUnitInterval_iff π a).mp ha,(entropyUnitInterval_iff π b).mp hb,
      entropyMidpoint_read π a b] with x hx hy heq
    exact heq.symm ▸ regularizedLogLoss_midpoint_gap hε he hx.1 hx.2 hy.1 hy.2
  have hmono := integral_mono_ae (hSq.div_const (16:ℝ))
    ((haI.add hbI).sub (hmI.const_mul (2:ℝ))) hpt
  have hAdd := integral_add haI hbI
  have hSub := integral_sub (haI.add hbI) (hmI.const_mul (2:ℝ))
  have hMul := integral_const_mul (μ:=π) (2:ℝ) (fun x => regularizedLogLoss ε (entropyMidpoint π a b x))
  simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub hmono
  rw [integral_div,hSub,hAdd,hMul] at hmono
  exact (div_le_div_of_nonneg_right (entropyL1_meanSquare_ge_distSq π ha hb)
    (by norm_num : 0≤(16:ℝ))).trans hmono

theorem regularizedLogIntegral_nonneg_in_hull {ε : ℝ} (hε : 0<ε)
    {I : Set {s : Set X // MeasurableSet s}} {a : EntropyL1 π} (ha : a∈entropyClosedHull π I) :
    0≤regularizedLogIntegral π ε a := by
  have h := (entropyUnitInterval_iff π a).mp (entropyClosedHull_subset_unit π I ha)
  exact integral_nonneg_of_ae (h.mono fun _ hx => regularizedLogLoss_nonneg hε hx.1 hx.2)

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedLogIntegral_midpointGap
