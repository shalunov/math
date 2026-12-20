module
public import SKScalarTopTopology
public import SKOriginalTerminalSignAtoms
public import SKArtificialBaseHeat
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory
namespace SK
open ScalarCascade

def lastVarianceClock (β r q : ℝ) : ℝ≥0 := Real.toNNReal (β^2*(q-r))

def printedEarlierMean (Γ β : ℝ) (X : Kern) (r q m x : ℝ) : ℝ :=
  tiltedStat (lastVarianceClock β r q)
    (fun y=>Real.exp (m*printedScalarTerminal Γ β X q y))
    (printedTerminalMean Γ β X q) x

/-- Exact finite-β input from the original selected scalar recursion
    on an isolated terminal interval. Each field below is an identity
    or integrability assertion for the actual stated tilted measure;
    none asserts positivity exclusion or overlaps already zero. -/
structure OriginalLastGapData (Γ β : ℝ) (X : Kern) (S : ℝ→ℝ)
    (T : Set ℝ) (r q : ℝ) where
  start : Measure ℝ
  start_prob : IsProbabilityMeasure start
  mass : ℝ
  mass_nonneg : 0≤mass
  artificial_mass : r∉T → mass=0
  slope_l2 : MemLp (deriv (printedEarlierMean Γ β X r q mass)) 2 start
  var_integrable : Integrable (fun x=>Var[printedTerminalMean Γ β X q;
    terminalHeatLaw (lastVarianceClock β r q) (fun y=>mass*printedScalarTerminal Γ β X q y) x]) start
  variance_contact_difference : (∫ x,Var[printedTerminalMean Γ β X q;
    terminalHeatLaw (lastVarianceClock β r q) (fun y=>mass*printedScalarTerminal Γ β X q y) x] ∂start)=q-r
  earlier_derivative : r∈T →
    HasDerivWithinAt S (β^2*(∫ x,(deriv (printedEarlierMean Γ β X r q mass) x)^2 ∂start)) (Ioi r) r

theorem original_terminal_mean_derivative {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) (q y : ℝ) :
    HasDerivAt (printedTerminalMean Γ β X q) (deriv (printedTerminalMean Γ β X q) y) y := by
  have := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have hh := terminal_mean_deriv (μ:=freeLoops 1 Γ β)
      (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
      (mean_abs β (0:Fin 1)) hB (β^2*q) y
  exact hh.deriv ▸ hh

/-- Exact positive-top exclusion at the original single spin, once
    the selected ASS/RPC variational and physical current data are
    established. In particular, the artificial zero, closed-support
    topology, 1/β factors, and q=1 exclusion are checked here. -/
theorem original_strict_scalar_top_zero {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) {S : ℝ→ℝ} (hS : Continuous S) (hS0 : 0≤S 0)
    {T : Set ℝ} (hTclosed : IsClosed T) (hT : T⊆Icc (0:ℝ) 1)
    (hMin : ∀ t∈T, IsMinOn (scalarPotential S) (Icc (0:ℝ) 1) t)
    {q U : ℝ} (hq : q∈T) (hU0 : 0≤U) (hU : U<1)
    (hPhysicalSlope : ∀ y, β*deriv (printedTerminalMean Γ β X q) y≤U)
    (ηq η1 : Measure ℝ) [IsProbabilityMeasure ηq] [IsProbabilityMeasure η1]
    (hS1 : S 1=∫ y,(printedTerminalMean Γ β X 1 y)^2 ∂η1)
    (hAcc : UniqueDiffWithinAt ℝ (T∩Iio q) q →
      HasDerivWithinAt S
        (β^2*(∫ y,(deriv (printedTerminalMean Γ β X q) y)^2 ∂ηq)) (T∩Iio q) q)
    (hGap : ∀ r : ℝ, 0≤r → r<q → (r∈T ∨ (r=0 ∧ T∩Iio q=∅)) →
      (∀ z∈Ioo r q,z∉T) → Nonempty (OriginalLastGapData Γ β X S T r q)) :
    q=0 := by
  let f := printedTerminalMean Γ β X q
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    fun y=>(original_terminal_mean_derivative hg hb X q y).continuousAt
  have hμ := free_prob hg hb 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have hMono : Monotone f := terminal_mean_monotone (μ:=freeLoops 1 Γ β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*q)
  have hNonneg (y : ℝ) : 0≤deriv f y :=
    terminal_mean_nonnegative_slope (μ:=freeLoops 1 Γ β) (mean_tame β (0:Fin 1)).1
      (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*q) y
  have hcap (y : ℝ) : |deriv f y|≤U/β := by
    rw [abs_of_nonneg (hNonneg y),le_div_iff₀ hb,mul_comm]
    exact hPhysicalSlope y
  have hCapF (y : ℝ) : |f y|≤1 := (printed_terminal_mean_strict hg hb X q y).le
  have hLip (y z : ℝ) : |f y-f z|≤(U/β)* |y-z| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ)
        (fun t _=>(original_terminal_mean_derivative hg hb X q t).differentiableAt)
        (fun t _=>by simpa only [Real.norm_eq_abs] using hcap t)
        convex_univ (mem_univ z) (mem_univ y)
  have h1 : S 1<1 := hS1 ▸ printed_terminal_S_one hg hb X η1
  have hEq (t : ℝ) (ht : t∈T) := contact_minimum hS hS0 h1 (hT ht) (hMin t ht)
  by_contra hne
  have hq0 : 0<q := lt_of_le_of_ne (hT hq).1 (Ne.symm hne)
  rcases scalar_top_cases hTclosed hT hq0 with he | ⟨r,hr₀,hr,hrt,hinterval⟩
  · have hi : Integrable (fun y=>(deriv f y)^2) ηq := Integrable.of_bound
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable ((U/β)^2)
      (Eventually.of_forall fun y=>by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcap y) 2)
    exact strict_pure_accumulation hi hb hU0 hU (Eventually.of_forall hcap)
      he (hEq q hq).2 (fun t ht=>(hEq t ht.1).2) (hAcc he)
  · obtain ⟨p⟩ := hGap r hr₀ hr hrt hinterval
    have := p.start_prob
    let v := lastVarianceClock β r q
    let g := fun y=>p.mass*printedScalarTerminal Γ β X q y
    have hm : Measurable g := measurable_const.mul
      ((continuous_iff_continuousAt.mpr fun y=>
        (scalar_terminal_actual_mean hg hb X q y).continuousAt).measurable)
    have hv : (v:ℝ)=β^2*(q-r) :=
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr.le))
    have hprev :
        (∫ x,deriv (printedEarlierMean Γ β X r q p.mass) x ∂p.start)≤1/β := by
      by_cases hin : r∈T
      · have hh := contact_right_slope hS hr₀ (hEq r hin).1 (hEq r hin).2 (hMin r hin)
          (p.earlier_derivative hin)
        exact start_slope_cap_from_quadratic p.slope_l2 hb hh
      · have hm0 := p.artificial_mass hin
        have hdZero (y : ℝ) :
            deriv (printedEarlierMean Γ β X r q p.mass) y≤U/β := by
          unfold printedEarlierMean
          rw [hm0]
          simp only [zero_mul,Real.exp_zero]
          exact zero_step_slope_cap hf.measurable (measurable_deriv f)
            (original_terminal_mean_derivative hg hb X q) hCapF hcap v y
        have hD := integral_mono (p.slope_l2.integrable (by norm_num : (1:ℝ≥0∞)≤2))
          (integrable_const (μ:=p.start) (U/β)) hdZero
        rw [integral_const,probReal_univ,one_smul] at hD
        exact hD.trans (by simpa only [one_div] using div_le_div_of_nonneg_right hU.le hb.le)
    refine strict_pure_last_gap hm hf.measurable hMono hCapF (p.mass*(B+|β^2*q| /2))
      p.mass β r q U hb hr hU0 hU p.mass_nonneg ?_ hLip v hv p.var_integrable
      (p.slope_l2.integrable (by norm_num : (1:ℝ≥0∞)≤2)) p.variance_contact_difference hprev
    intro y
    change p.mass * printedScalarTerminal Γ β X q y ≤ p.mass*(B+|β^2*q| /2)+p.mass* |y|
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (terminal_value_upper (μ:=freeLoops 1 Γ β)
        (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1
        (mean_abs β (0:Fin 1)) hB (β^2*q) y) p.mass_nonneg

/-- Source-level exact remaining boundary: the genuine integrated
    mixed-current comparison at the physical terminal produces the
    strict slope; the selected-cascade identities remain required. -/
theorem original_strict_scalar_top_from_integrated_currents {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) {S : ℝ→ℝ} (hS : Continuous S) (hS0 : 0≤S 0)
    {T : Set ℝ} (hTclosed : IsClosed T) (hT : T⊆Icc (0:ℝ) 1)
    (hMin : ∀ t∈T, IsMinOn (scalarPotential S) (Icc (0:ℝ) 1) t)
    {q χ d b aR : ℝ} (hq : q∈T)
    (hχ₀ : 0≤χ) (hχ : χ<1) (hd : 0≤d) (hb0 : 0≤b) (haR : aR≤1)
    (hsmall : χ*b<(1-χ)^2) (hforward : d≤χ*aR*(d+b))
    (hpoint : ∀ y, let u := β*deriv (printedTerminalMean Γ β X q) y
      u≤χ+χ*(d+b)*u)
    (ηq η1 : Measure ℝ) [IsProbabilityMeasure ηq] [IsProbabilityMeasure η1]
    (hS1 : S 1=∫ y,(printedTerminalMean Γ β X 1 y)^2 ∂η1)
    (hAcc : UniqueDiffWithinAt ℝ (T∩Iio q) q →
      HasDerivWithinAt S
        (β^2*(∫ y,(deriv (printedTerminalMean Γ β X q) y)^2 ∂ηq)) (T∩Iio q) q)
    (hGap : ∀ r : ℝ, 0≤r → r<q → (r∈T ∨ (r=0 ∧ T∩Iio q=∅)) →
      (∀ z∈Ioo r q,z∉T) → Nonempty (OriginalLastGapData Γ β X S T r q)) :
    q=0 := by
  obtain ⟨U,hU0,hU,hSlope⟩ := strict_mixed_response_cap
    (u:=fun y=>β*deriv (printedTerminalMean Γ β X q) y)
    hχ₀ hχ hd hb0 haR hsmall hforward hpoint
  exact original_strict_scalar_top_zero hg hb X hS hS0 hTclosed hT hMin hq
    hU0 hU hSlope ηq η1 hS1 hAcc hGap

end SK
end
end
#print axioms SK.original_terminal_mean_derivative
#print axioms SK.original_strict_scalar_top_zero

#print axioms SK.original_strict_scalar_top_from_integrated_currents
