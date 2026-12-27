import A21WeakConvergence

open Set Filter MeasureTheory
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem tendsto_tag_error {l : Filter I} (p : Fin 4 → Fin 4)
    {f : I → Fin 4 → X → X} {g : Fin 4 → X → X}
    (hf : ∀ i, Measurable (skew p (f i))) (hg : Measurable (skew p g))
    (h : ∀ j {A : Set X}, MeasurableSet A →
      Tendsto (fun i => μ ((f i j ⁻¹' A) ∆ (g j ⁻¹' A))) l (𝓝 0))
    {A : Set (Fin 4 × X)} (hA : MeasurableSet A) :
    Tendsto (fun i => law μ ((skew p (f i) ⁻¹' A) ∆ (skew p g ⁻¹' A))) l (𝓝 0) := by
  simp_rw [fun i => tag_error μ p (f i) g (hf i hA) (hg hA), tsum_fintype]
  have hslice (j : Fin 4) : MeasurableSet (slice A (p j)) :=
    (measurable_const.prodMk measurable_id : Measurable (liftTag (p j))) hA
  have hh (j : Fin 4) :
      Tendsto (fun i => (4 : ℝ≥0∞)⁻¹ *
        μ ((f i j ⁻¹' slice A (p j)) ∆ (g j ⁻¹' slice A (p j)))) l (𝓝 0) := by
    have h' := ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)⁻¹) (h j (hslice j))
      (Or.inr (by simp))
    simpa only [mul_zero] using h'
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin 4))
      (fun j _ => hh j)

theorem transport_error {e : X → Y} {q : Y → X}
    (he : MeasurePreserving e μ ν) (hq : MeasurePreserving q ν μ) {f g : X → X}
    (hf : Measurable f) (hg : Measurable g) {B : Set Y} (hB : MeasurableSet B) :
    ν (((e ∘ f ∘ q) ⁻¹' B) ∆ ((e ∘ g ∘ q) ⁻¹' B)) =
      μ ((f ⁻¹' (e ⁻¹' B)) ∆ (g ⁻¹' (e ⁻¹' B))) := by
  have hD := (hf (he.measurable hB)).symmDiff (hg (he.measurable hB))
  change ν (q ⁻¹' ((f ⁻¹' (e ⁻¹' B)) ∆ (g ⁻¹' (e ⁻¹' B)))) = _
  exact hq.measure_preimage hD.nullMeasurableSet

end A21Weak

