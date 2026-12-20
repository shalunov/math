module

public import SKR102SmallPositiveGenericProbeFamily
public import SKR102ExactPeriodicOscillatorPSD

@[expose] public section


noncomputable section
open Filter MeasureTheory Set Micro WardSpectral
open scoped Topology RealInnerProductSpace BigOperators Classical
namespace SK

/-- Actual truncated positive oscillator clock PSD, passed to its exact
L² sum by the same finite sums carrying this chosen physical K. -/
theorem R102SmallPositiveGenericProbe.positiveClock
    {Γ β u w ε δ : ℝ} {hb : 0<β}
    (s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ) :
    SK.positiveClock (u • probeMark hb w+s.L) := by
  let V := fun j=>s.strength j • probeMark hb (s.freq j)
  let K := u • probeMark hb w+s.L
  have A (j : ℕ) : SK.positiveClock (V j) :=
    cone_smul (s.strength_pos j).le (r102_original_positive_oscillator_clock hb (s.freq_pos j))
  have cv (a b : ClockVector) : Tendsto (fun n=>inner ℝ (clockRank a b) (∑ j∈Finset.range n,V j))
      atTop (𝓝 (inner ℝ (clockRank a b) K)) :=
    ((continuous_const.inner continuous_id).tendsto K).comp s.literal_mark.tendsto_sum_nat
  constructor
  · intro a b
    apply tendsto_nhds_unique ((cv a b).congr ?_) (cv b a)
    intro n
    have hSym (j : ℕ) : inner ℝ (clockRank a b) (V j)=inner ℝ (clockRank b a) (V j) :=
      (A j).1 a b
    simp only [inner_sum,hSym]
  · intro a
    apply ge_of_tendsto (cv a a)
    exact Eventually.of_forall fun n=>by
      rw [inner_sum]
      exact Finset.sum_nonneg fun j _=>(A j).2 a

/-- Exact new family producer for the same-X pressure client. P is
the remaining matched fixed-mark primal LAW input; positivity of the
external clock and finite half-reflection come from this chosen mark,
rather than from a different perturbation. -/
theorem r102_attach_on_chosen_positive_generic_admissible_family
    {Γ β δ : ℝ} {hb : 0<β} (P : Kern→Prop)
    (f : ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ s : R102SmallPositiveGenericProbe (Γ:=Γ) hb u w ε δ,
        P (u • probeMark hb w+s.L)) :
    ∀ w>0,∀ᶠ u : ℝ in 𝓝[>] 0,∀ ε>0,
      ∃ L,PositiveHarmonics hb ε L ∧
        let K := u • probeMark hb w+L
        R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb K ∧
          positiveClock K ∧ R102MarkedFiniteHalfReflection Γ β 0 K ∧ P K := by
  intro w hw
  filter_upwards [f w hw] with u hu ε he
  obtain ⟨s,h⟩ := hu ε he
  exact ⟨s.L,s.aux,s.phase,s.positiveClock,s.half_reflection,h⟩

#print axioms R102SmallPositiveGenericProbe.positiveClock
#print axioms r102_attach_on_chosen_positive_generic_admissible_family
end SK
