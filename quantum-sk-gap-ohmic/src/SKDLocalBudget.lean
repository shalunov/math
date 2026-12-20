module
public import SKDGaussianPair

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {ω : Measure GramPoint} [IsProbabilityMeasure ω] {Y : P → GramPoint → ℝ}
variable {b c : GramPoint}


def chargeAverage (Γ : ℝ) (hb : 0 < β) (ω : Measure GramPoint) (Y : P → GramPoint → ℝ)
    (ε : ℝ) (g : P) (b : GramPoint) :=
  (∫ c in Metric.ball b ε, pairCharge Γ hb Y g b c ∂ω) / ω.real (Metric.ball b ε)

theorem ball_mass_meas (ω : Measure GramPoint) [IsProbabilityMeasure ω] (ε : ℝ) :
    Measurable (fun b => ω.real (Metric.ball b ε)) := by
  have m : MeasurableSet {p : GramPoint × GramPoint | p.2 ∈ Metric.ball p.1 ε} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have t : Measurable (fun z : GramPoint × GramPoint =>
      (Metric.ball z.1 ε).indicator (fun _ => (1:ℝ)) z.2) :=
    Measurable.ite m measurable_const measurable_const
  have u := (t.stronglyMeasurable.integral_prod_right' (ν:=ω)).measurable
  simpa only [integral_indicator Metric.isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul,mul_one] using u

omit [IsProbabilityMeasure μ] in
theorem charge_average_meas (hg : 0 ≤ Γ) (h : fieldMarginals hb ω μ Y) (ε : ℝ) :
    Measurable (Function.uncurry (chargeAverage Γ hb ω Y ε)) := by
  let I := fun z : (P × GramPoint) × GramPoint =>
    (Metric.ball z.1.2 ε).indicator (pairCharge Γ hb Y z.1.1 z.1.2) z.2
  have m : Measurable I :=
    Measurable.ite (measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst))
      measurable_const) ((charge_meas hg hb h.1).comp (show Measurable
        (fun z : (P × GramPoint) × GramPoint => (z.1.1,z.1.2,z.2)) by fun_prop)) measurable_const
  have u := (m.stronglyMeasurable.integral_prod_right' (ν:=ω)).measurable
  simp only [I,integral_indicator Metric.isOpen_ball.measurableSet] at u
  exact u.div ((ball_mass_meas ω ε).comp measurable_snd)

theorem charge_average_bound (hg : 0 ≤ Γ) (h : fieldMarginals hb ω μ Y) {ε : ℝ} (e : 0 < ε) :
    Integrable (Function.uncurry (chargeAverage Γ hb ω Y ε)) (μ.prod ω) ∧
    (∫ g, ∫ b, chargeAverage Γ hb ω Y ε g b ∂ω ∂μ) ≤ ε * scanConstant β := by
  suffices Integrable (Function.uncurry (chargeAverage Γ hb ω Y ε)) (μ.prod ω) ∧
      (∫ g, ∫ b, chargeAverage Γ hb ω Y ε g b ∂ω ∂μ) ≤ ω.real Set.univ * (ε * scanConstant β) by
    simpa using this
  apply swap_upper (charge_average_meas hg h ε)
  filter_upwards [charge_integral hg h e,Measure.support_mem_ae] with b a w
  have u : Measurable (Function.uncurry (fun g c => pairCharge Γ hb Y g b c)) :=
    (charge_meas hg hb h.1).comp
      (show Measurable (fun p : P × GramPoint => (p.1,b,p.2)) by fun_prop)
  obtain ⟨i,j⟩ := swap_upper u (a.mono fun c z => ⟨fun _ => charge_nonneg hg hb ..,z⟩)
  have q : 0 < ω.real (Metric.ball b ε) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall b).mp w _ (Metric.ball_mem_nhds b e)).ne' (measure_ne_top _ _)
  refine ⟨fun g => div_nonneg (integral_nonneg fun c => charge_nonneg hg hb ..) q.le,
    i.integral_prod_left.div_const _,?_⟩
  unfold chargeAverage
  rw [integral_div,div_le_iff₀ q,mul_comm]
  simpa only [measureReal_def,Measure.restrict_apply_univ] using j

-- REPORTS
end SK
end
end
#check SK.ball_mass_meas
#print axioms SK.ball_mass_meas
#check SK.charge_average_meas
#print axioms SK.charge_average_meas
#check SK.charge_average_bound
#print axioms SK.charge_average_bound
