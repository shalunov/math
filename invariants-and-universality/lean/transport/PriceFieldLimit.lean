module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Borel coordinate limits, support repair, and exact pointwise coverage. -/

public section
open scoped ENNReal Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

/-- A jointly measurable real sequence has a measurable limit with any
fixed default on its Borel nonconvergence set. -/
theorem exists_measurable_limit_with_default
    {Z : Type*} [MeasurableSpace Z] (F : ℕ → Z → ℝ)
    (hF : ∀ n, Measurable (F n)) (W : ℝ) :
    ∃ V : Z → ℝ, Measurable V ∧ ∀ z,
      ((∃ c, Tendsto (fun n => F n z) atTop (𝓝 c)) →
        Tendsto (fun n => F n z) atTop (𝓝 (V z))) ∧
      ((¬ ∃ c, Tendsto (fun n => F n z) atTop (𝓝 c)) → V z = W) := by
  classical
  let G : Set Z := {z | ∃ c, Tendsto (fun n => F n z) atTop (𝓝 c)}
  let V : Z → ℝ := fun z => if z ∈ G then limUnder atTop (fun n => F n z) else W
  have hG : MeasurableSet G := measurableSet_exists_tendsto hF
  have hv : Measurable (fun z => limUnder atTop (fun n => F n z)) :=
    (StronglyMeasurable.limUnder (fun n => (hF n).stronglyMeasurable)).measurable
  refine ⟨V, hv.piecewise hG measurable_const, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    have hz : z ∈ G := ⟨c, hc⟩
    simpa only [V, ite_eq_left hz, hc.limUnder_eq] using hc
  · intro hz
    exact ite_eq_right hz

/-- Summable integrals of absolute successive differences give almost-everywhere
convergence, with no a priori common exceptional set between different laws. -/
theorem ae_exists_limit_of_summable_lintegral_edist
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ)
    (hF : ∀ n, Measurable (F n))
    (hsum : (∑' n, ∫⁻ x, edist (F n x) (F (n + 1) x) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => F n x) atTop (𝓝 c) := by
  have hM (n : ℕ) : Measurable (fun x => edist (F n x) (F (n + 1) x)) :=
    (hF n).edist (hF (n + 1))
  have hI : (∫⁻ x, ∑' n, edist (F n x) (F (n + 1) x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hM n).aemeasurable)]
    exact hsum
  filter_upwards [ae_lt_top (Measurable.tsum hM) hI] with x hx
  have hs : Summable (fun n => dist (F n x) (F (n + 1) x)) := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n => nndist (F n x) (F (n + 1) x))).mp
    simpa only [edist_nndist] using hx.ne
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)

variable {T A B : Type*} [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]

private theorem limit_bounds_of_default {Z : Type*} (W : ℝ) (hW : 0 ≤ W)
    (u : ℕ → Z → ℝ) (U : Z → ℝ) (z : Z)
    (hbd : ∀ n, 0 ≤ u n z ∧ u n z ≤ W)
    (hg : (∃ c, Tendsto (fun n => u n z) atTop (𝓝 c)) →
      Tendsto (fun n => u n z) atTop (𝓝 (U z)))
    (hb : (¬ ∃ c, Tendsto (fun n => u n z) atTop (𝓝 c)) → U z = W) :
    0 ≤ U z ∧ U z ≤ W := by
  by_cases h : ∃ c, Tendsto (fun n => u n z) atTop (𝓝 c)
  · exact ⟨ge_of_tendsto' (hg h) (fun n => (hbd n).1),
      le_of_tendsto' (hg h) (fun n => (hbd n).2)⟩
  · rw [hb h]
    exact ⟨hW, le_rfl⟩

/-- A single Borel repaired limit from jointly measurable prices. Failures of
convergence are set to the bound separately on each marginal. Hence every
pair is covered, including pairs on marginal null strips. Almost-everywhere
convergence is only per parameter, not relative to an assumed prior on T. -/
theorem exists_jointly_measurable_repaired_price_limit
    (μ : T → Measure A) (ν : T → Measure B)
    (hμf : ∀ t, IsFiniteMeasure (μ t)) (hνf : ∀ t, IsFiniteMeasure (ν t))
    (f : ℕ → T × A → ℝ) (g : ℕ → T × B → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (W : ℝ) (hW : 0 ≤ W)
    (hfbd : ∀ n z, 0 ≤ f n z ∧ f n z ≤ W) (hgbd : ∀ n z, 0 ≤ g n z ∧ g n z ≤ W)
    (hfconv : ∀ t, ∀ᵐ x ∂μ t, ∃ c, Tendsto (fun n => f n (t,x)) atTop (𝓝 c))
    (hgconv : ∀ t, ∀ᵐ y ∂ν t, ∃ c, Tendsto (fun n => g n (t,y)) atTop (𝓝 c))
    (w : T → A → B → ℝ) (hw : ∀ t x y, w t x y ≤ W)
    (hcov : ∀ t x y, ∀ᶠ n in atTop, w t x y ≤ f n (t,x) + g n (t,y))
    (v : T → ℝ) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hcost : ∀ t n, (∫ x, f n (t,x) ∂μ t) + (∫ y, g n (t,y) ∂ν t) ≤ v t + d n) :
    ∃ (F : T × A → ℝ) (G : T × B → ℝ), Measurable F ∧ Measurable G ∧
      (∀ z, 0 ≤ F z ∧ F z ≤ W) ∧ (∀ z, 0 ≤ G z ∧ G z ≤ W) ∧
      (∀ t x y, w t x y ≤ F (t,x) + G (t,y)) ∧
      ∀ t, (∫ x, F (t,x) ∂μ t) + (∫ y, G (t,y) ∂ν t) ≤ v t := by
  classical
  obtain ⟨F, hF, hfl⟩ := exists_measurable_limit_with_default f hf W
  obtain ⟨G, hG, hgl⟩ := exists_measurable_limit_with_default g hg W
  have hFb (z : T × A) := limit_bounds_of_default W hW f F z (fun n => hfbd n z) (hfl z).1 (hfl z).2
  have hGb (z : T × B) := limit_bounds_of_default W hW g G z (fun n => hgbd n z) (hgl z).1 (hgl z).2
  refine ⟨F, G, hF, hG, hFb, hGb, ?_, ?_⟩
  · intro t x y
    by_cases hx : ∃ c, Tendsto (fun n => f n (t,x)) atTop (𝓝 c)
    · by_cases hy : ∃ c, Tendsto (fun n => g n (t,y)) atTop (𝓝 c)
      · exact ge_of_tendsto (((hfl _).1 hx).add ((hgl _).1 hy)) (hcov t x y)
      · rw [(hgl _).2 hy]
        exact (hw t x y).trans (le_add_of_nonneg_left (hFb _).1)
    · rw [(hfl _).2 hx]
      exact (hw t x y).trans (le_add_of_nonneg_right (hGb _).1)
  · intro t
    have := hμf t
    have := hνf t
    have hf' : Tendsto (fun n => ∫ x, f n (t,x) ∂μ t) atTop (𝓝 (∫ x, F (t,x) ∂μ t)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => W)
        (fun n => ((hf n).comp measurable_prodMk_left).aestronglyMeasurable)
        (integrable_const W) (fun n => Eventually.of_forall fun x => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (hfbd n (t,x)).1]
        exact (hfbd n (t,x)).2
      · exact (hfconv t).mono fun x hx => (hfl (t,x)).1 hx
    have hg' : Tendsto (fun n => ∫ y, g n (t,y) ∂ν t) atTop (𝓝 (∫ y, G (t,y) ∂ν t)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => W)
        (fun n => ((hg n).comp measurable_prodMk_left).aestronglyMeasurable)
        (integrable_const W) (fun n => Eventually.of_forall fun y => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (hgbd n (t,y)).1]
        exact (hgbd n (t,y)).2
      · exact (hgconv t).mono fun y hy => (hgl (t,y)).1 hy
    have hlim : Tendsto (fun n => v t + d n) atTop (𝓝 (v t)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := v t)).add hd
    exact le_of_tendsto_of_tendsto' (hf'.add hg') hlim (hcost t)

end InvariantsUniversality.Transport.FiniteObservable

