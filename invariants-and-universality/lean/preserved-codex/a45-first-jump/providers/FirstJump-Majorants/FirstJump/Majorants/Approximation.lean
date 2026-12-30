import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximating a joint open event

Take one increasing sequence of continuous approximants on the whole product.
Integrating out the shift leaves one common approximation for every cylinder.
-/

open Set MeasureTheory Filter TopologicalSpace Topology
open scoped NNReal

noncomputable section
namespace FirstJump.Majorants

variable {Z Ω : Type} [TopologicalSpace Z] [TopologicalSpace Ω]

structure Approx (f : Z → ℝ) where
  a : ℕ → Z → ℝ
  cont : ∀ n, Continuous (a n)
  unit : ∀ n z, a n z ∈ Icc 0 1
  mono : Monotone a
  lim : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (f z))

namespace Approx

variable {f : Z → ℝ} (A : Approx f)

theorem le (n : ℕ) (z : Z) : A.a n z ≤ f z :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (A.lim z)
    ((eventually_ge_atTop n).mono fun _ h => A.mono h z)

include A in
theorem bound (z : Z) : f z ∈ Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (A.lim z) (Eventually.of_forall fun n => A.unit n z)

include A in
theorem lsc : LowerSemicontinuous f := by
  intro z y hy
  obtain ⟨n,hn⟩ := ((A.lim z).eventually (lt_mem_nhds hy)).exists
  exact ((A.cont n).continuousAt.eventually (lt_mem_nhds hn)).mono fun x hx =>
    lt_of_lt_of_le hx (A.le n x)

def comp {g : Ω → Z} (hg : Continuous g) : Approx (f ∘ g) where
  a n := A.a n ∘ g
  cont n := (A.cont n).comp hg
  unit n w := A.unit n (g w)
  mono _ _ h w := A.mono h (g w)
  lim w := A.lim (g w)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
theorem integ_of_bounds {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ w, g w ∈ Icc 0 1) :
    Integrable g ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb w).1]
  exact (hb w).2

variable {g : Z × Ω → ℝ} (D : Approx g)

theorem integ (n : ℕ) (z : Z) : Integrable (fun w => D.a n (z,w)) ν :=
  integ_of_bounds ((D.cont n).comp (continuous_const.prodMk continuous_id)).measurable
    fun _ => D.unit n _

include D in
theorem limit_integ (z : Z) : Integrable (fun w => g (z,w)) ν := by
  have H := D.comp (g := fun w : Ω => (z,w)) (continuous_const.prodMk continuous_id)
  exact integ_of_bounds H.lsc.measurable H.bound

theorem lim_integral (z : Z) : Tendsto (fun n => ∫ w, D.a n (z,w) ∂ν) atTop
    (𝓝 (∫ w, g (z,w) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (D.integ n z).aestronglyMeasurable) (integrable_const _) ?_
    (ae_of_all _ fun w => D.lim (z,w))
  intro n
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (D.unit n _).1]
  exact (D.unit n _).2

variable [FirstCountableTopology Z]

theorem cont_integral (n : ℕ) :
    Continuous (fun z => ∫ w, D.a n (z,w) ∂ν) := by
  refine continuous_of_dominated (bound := fun _ => (1:ℝ))
    (fun z => (D.integ n z).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun w => (D.cont n).comp (continuous_id.prodMk continuous_const))
  intro z
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (D.unit n _).1]
  exact (D.unit n _).2

def average (ρ : Measure Ω) [IsProbabilityMeasure ρ] : Approx (fun z => ∫ w, g (z,w) ∂ρ) where
  a n z := ∫ w, D.a n (z,w) ∂ρ
  cont n := D.cont_integral n
  unit n z := by
    refine ⟨integral_nonneg (fun w => (D.unit n _).1), ?_⟩
    simpa using integral_mono (D.integ (ν := ρ) n z) (integrable_const (1:ℝ))
      (fun w => (D.unit n (z,w)).2)
  mono _ _ h z := integral_mono (D.integ _ z) (D.integ _ z) (fun w => D.mono h (z,w))
  lim z := D.lim_integral z

end Approx

private theorem width_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

def openApprox [MetrizableSpace Z] {E : Set Z} (hE : IsOpen E) :
    Approx (E.indicator fun _ => (1 : ℝ)) := by
  letI := TopologicalSpace.metrizableSpaceMetric Z
  refine ⟨fun n z => 1 - (thickenedIndicator (width_pos n) Eᶜ z : ℝ), ?_, ?_, ?_, ?_⟩
  · intro n
    exact continuous_const.sub
      (NNReal.continuous_coe.comp (thickenedIndicator (width_pos n) Eᶜ).continuous)
  · intro n z
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (NNReal.coe_nonneg _)⟩
    exact_mod_cast thickenedIndicator_le_one (width_pos n) Eᶜ z
  · intro n m h z
    apply sub_le_sub_left
    exact NNReal.coe_le_coe.mpr (thickenedIndicator_mono _ _
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) Eᶜ z)
  · intro z
    have ht := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure
      width_pos tendsto_one_div_add_atTop_nhds_zero_nat Eᶜ) z
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (NNReal.continuous_coe.continuousAt.tendsto.comp ht)
    rw [hE.isClosed_compl.closure_eq] at h
    by_cases hz : z ∈ E <;> simpa [hz, Function.comp_def] using h

/-- The value of a section of an event under the conditional shift law. -/
def sectionProb [MeasurableSpace Ω] (ρ : Measure Ω) (E : Set (Z × Ω)) (z : Z) : ℝ :=
  ρ.real {s | (z,s) ∈ E}

def sectionApprox [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [MetrizableSpace Z] [MetrizableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {E : Set (Z × Ω)} (hE : IsOpen E) : Approx (sectionProb ρ E) := by
  have he : sectionProb ρ E = fun z => ∫ s, E.indicator (fun _ => (1:ℝ)) (z,s) ∂ρ := by
    ext z
    have hs : MeasurableSet {s | (z,s) ∈ E} :=
      (hE.preimage (continuous_const.prodMk continuous_id)).measurableSet
    change ρ.real _ = ∫ s, ({s | (z,s) ∈ E} : Set Ω).indicator (fun _ => (1:ℝ)) s ∂ρ
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [he]
  exact (openApprox hE).average ρ


open scoped unitInterval

/-- An arbitrary unit-valued lower semicontinuous function is a section
probability for the open strict subgraph. -/
def lscApprox [MetrizableSpace Z] {f : Z → ℝ} (hf : LowerSemicontinuous f)
    (hb : ∀ z, f z ∈ Icc 0 1) : Approx f := by
  let E : Set (Z × I) := {p | p.2.val < f p.1}
  have he : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨c,hc,hc'⟩ := exists_between (show p.2.val < f p.1 from hp)
    have ho := (isOpen_lt (continuous_subtype_val.comp
      (continuous_snd (X := Z) (Y := I))) (continuous_const (y := c))).inter
        ((hf.isOpen_preimage c).preimage continuous_fst)
    exact mem_of_superset (ho.mem_nhds (show p ∈ _ from ⟨hc,hc'⟩))
      (fun q h => show q.2.val < f q.1 from lt_trans (show q.2.val < c from h.1) (show c < f q.1 from h.2))
  have eq : sectionProb volume E = f := by
    funext z
    change (volume (Iio (⟨f z,hb z⟩ : I))).toReal = f z
    rw [unitInterval.volume_Iio, ENNReal.toReal_ofReal (hb z).1]
  exact eq ▸ sectionApprox volume he

end FirstJump.Majorants
