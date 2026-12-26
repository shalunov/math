module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section
variable {S : Type*} [MeasurableSpace S]

private theorem lintegral_lower_of_ae_unit_limit (μ : Measure S)
    (f : ℕ → S → ℝ≥0∞) (g : S → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (c : ℝ≥0∞) (hc : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 c)) :
    (∫⁻ x, g x ∂μ) ≤ c := by
  calc
    (∫⁻ x, g x ∂μ) = ∫⁻ x, Filter.liminf (fun n => f n x) atTop ∂μ :=
      lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
      lintegral_liminf_le (μ := μ) hf
    _ = c := hc.liminf_eq

private theorem lintegral_unit_split (μ : Measure S) (g : S → ℝ≥0∞)
    (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ x, g x ∂μ) + (∫⁻ x, (1 - g x) ∂μ) = μ univ := by
  calc
    (∫⁻ x, g x ∂μ) + (∫⁻ x, (1 - g x) ∂μ) =
        ∫⁻ x, g x + (1 - g x) ∂μ := (lintegral_add_left hg _).symm
    _ = ∫⁻ _ : S, (1 : ℝ≥0∞) ∂μ :=
      lintegral_congr (fun x => add_tsub_cancel_of_le (hg₁ x))
    _ = μ univ := by rw [lintegral_const, one_mul]

/-- On a finite measure space an AE limit of a stream in [0,1] keeps a
mass that is exactly constant eventually. Fatou on the stream and on its
complement suffices; no dominated-convergence module is needed. -/
theorem lintegral_of_eventually_exact_unit_energy_stream
    (μ : Measure S) [IsFiniteMeasure μ] (f : ℕ → S → ℝ≥0∞) (g : S → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hf₁ : ∀ n x, f n x ≤ 1) (hg₁ : ∀ x, g x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (c : ℝ≥0∞) (hExact : (fun n => ∫⁻ x, f n x ∂μ) =ᶠ[atTop] fun _ => c) :
    (∫⁻ x, g x ∂μ) = c := by
  have hM : μ univ ≠ ∞ := measure_ne_top _ _
  have hc : c ≤ μ univ := by
    obtain ⟨n, hn⟩ := hExact.exists
    change (∫⁻ x, f n x ∂μ) = c at hn
    rw [← hn]
    calc
      (∫⁻ x, f n x ∂μ) ≤ ∫⁻ _ : S, (1 : ℝ≥0∞) ∂μ := lintegral_mono (hf₁ n)
      _ = μ univ := by rw [lintegral_const, one_mul]
  have hcfin : c ≠ ∞ := ne_top_of_le_ne_top hM hc
  have hcLim : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 c) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).congr' hExact.symm
  have hLow := lintegral_lower_of_ae_unit_limit μ f g hf hlim c hcLim
  let f' (n : ℕ) (x : S) := 1 - f n x
  let g' (x : S) := 1 - g x
  let c' := μ univ - c
  have hf' (n : ℕ) : Measurable (f' n) := measurable_const.sub (hf n)
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => f' n x) atTop (𝓝 (g' x)) := by
    filter_upwards [hlim] with x hx
    exact (ENNReal.continuous_sub_left ENNReal.one_lt_top.ne).continuousAt.tendsto.comp hx
  have hExact' : (fun n => ∫⁻ x, f' n x ∂μ) =ᶠ[atTop] fun _ => c' := by
    filter_upwards [hExact] with n hn
    apply ENNReal.eq_sub_of_add_eq hcfin
    calc
      (∫⁻ x, f' n x ∂μ) + c = (∫⁻ x, f n x ∂μ) + (∫⁻ x, f' n x ∂μ) := by rw [hn, add_comm]
      _ = μ univ := lintegral_unit_split μ (f n) (hf n) (hf₁ n)
  have hcLim' : Tendsto (fun n => ∫⁻ x, f' n x ∂μ) atTop (𝓝 c') :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c') atTop (𝓝 c')).congr' hExact'.symm
  have hLow' := lintegral_lower_of_ae_unit_limit μ f' g' hf' hlim' c' hcLim'
  have hGfin : (∫⁻ x, g' x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hM (hLow'.trans tsub_le_self)
  refine le_antisymm hLow (ENNReal.le_of_add_le_add_right hGfin ?_)
  calc
    c + (∫⁻ x, g' x ∂μ) ≤ c + c' := by gcongr
    _ = μ univ := add_tsub_cancel_of_le hc
    _ = (∫⁻ x, g x ∂μ) + (∫⁻ x, g' x ∂μ) := (lintegral_unit_split μ g hg hg₁).symm

/-- A genuine stock measure given by the lower integral on measurable
events, without depending on the later WithDensity import bundle. -/
def actualEnergyDensityMeasure (μ : Measure S) (d : S → ℝ≥0∞) : Measure S :=
  Measure.ofMeasurable (fun A _ => ∫⁻ x in A, d x ∂μ) (by simp)
    (fun _ hA hd => lintegral_iUnion hA hd d)

theorem actualEnergyDensityMeasure_apply (μ : Measure S) (d : S → ℝ≥0∞)
    {A : Set S} (hA : MeasurableSet A) :
    actualEnergyDensityMeasure μ d A = ∫⁻ x in A, d x ∂μ :=
  Measure.ofMeasurable_apply A hA

#print axioms lintegral_of_eventually_exact_unit_energy_stream
#print axioms actualEnergyDensityMeasure_apply
end
end InvariantsUniversality.InvariantChoice.Concentration1021
