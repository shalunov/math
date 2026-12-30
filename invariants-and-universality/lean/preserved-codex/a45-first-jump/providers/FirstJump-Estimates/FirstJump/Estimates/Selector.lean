import JPCube
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite selectors and their unnormalized laws.  Blank cells have mass zero. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace FirstJump.Estimates

abbrev Tape := ℕ → Bool
abbrev Pair := Tape × Tape
abbrev μ := fairHaar
abbrev ν := μ.prod μ
abbrev Ω := Pair × Tape

def bits (k : ℕ) (u : Tape) : Fin k → Bool := fun i => u i.val

theorem bits_measurable (k : ℕ) : Measurable (bits k) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

structure Selector where
  k : ℕ
  l : ℕ
  table : (Fin l → Bool) → Option (Fin k → Bool)

instance : Countable Selector :=
  Function.Injective.countable (f := fun q : Selector =>
    (⟨q.k, q.l, q.table⟩ : Σ k l : ℕ, (Fin l → Bool) → Option (Fin k → Bool))) (by
      rintro ⟨k,l,t⟩ ⟨k',l',t'⟩ h
      cases h
      rfl)

def Selector.read (q : Selector) (r : Tape) := q.table (bits q.l r)

def Selector.Matches (q : Selector) (T : Tape → Tape → Tape) (z : Tape) : Prop :=
  ∀ᵐ r ∂μ, q.read r = none ∨ q.read r = some (bits q.k (T r z))

def Selector.event (q : Selector) : Set Pair :=
  {p | q.read p.1 = some (bits q.k p.2)}

theorem Selector.event_measurable (q : Selector) : MeasurableSet q.event := by
  have h := ((bits_measurable q.l).comp (measurable_fst (β := Tape))).prodMk
    ((bits_measurable q.k).comp measurable_snd)
  exact h (t := {p | q.table p.1 = some p.2}) (Set.to_countable _).measurableSet

def Selector.law (q : Selector) : Measure Pair :=
  ((2 : ℝ≥0)^q.k) • ν.restrict q.event

instance (q : Selector) : IsFiniteMeasure q.law := by unfold Selector.law; infer_instance

theorem Selector.law_eq (q : Selector) :
    q.law = (2 : ℝ≥0∞)^q.k • ν.restrict q.event := by
  rw [Selector.law, ENNReal.smul_def, ENNReal.coe_pow, ENNReal.coe_ofNat]

def lift (f : Tape → Tape) : Pair → Pair := Prod.map f id

theorem lift_measurable {f : Tape → Tape} (h : Measurable f) : Measurable (lift f) :=
  h.prodMap measurable_id

theorem map_pair_le {α : Type} [MeasurableSpace α] {f : Tape → α} {ρ : Measure α}
    {c : ℝ≥0∞} (hf : Measurable f) (h : μ.map f ≤ c • ρ) :
    ν.map (Prod.map f (id : Tape → Tape)) ≤ c • ρ.prod μ := by
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, ← Measure.prod_smul_left]
  exact Measure.prod_mono h le_rfl

theorem Selector.marginal (q : Selector) {f : Tape → Tape} {c : ℝ≥0∞}
    (hf : Measurable f) (h : μ.map f ≤ c • μ) :
    q.law.map (lift f) ≤ ((2 : ℝ≥0∞)^q.k * c) • ν := by
  rw [q.law_eq, Measure.map_smul _ (lift_measurable hf).aemeasurable, mul_smul]
  have h' : (ν.restrict q.event).map (lift f) ≤ c • ν :=
    (Measure.map_mono Measure.restrict_le_self (lift_measurable hf)).trans (map_pair_le hf h)
  intro s
  exact mul_le_mul_right (h' s) _

theorem Selector.fst_ae (q : Selector) {p : Tape → Prop} (h : ∀ᵐ r ∂μ, p r) :
    ∀ᵐ a ∂q.law, p a.1 := by
  rw [q.law_eq]
  exact Measure.smul_absolutelyContinuous.ae_le
    (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h))

/-- Integrate a nonnegative test through a dominated law. -/
theorem density_integral {α : Type} [MeasurableSpace α] {ρ : Measure α} {F : α → Pair}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hm : Measurable F) (hl : ρ.map F ≤ c • ν)
    {g : Pair → ℝ} (hg : Integrable g ν) (hn : 0 ≤ g) :
    (∫ a, g (F a) ∂ρ) ≤ c.toReal * ∫ y, g y ∂ν := by
  have hi := hg.smul_measure hc
  rw [← integral_map hm.aemeasurable (hi.mono_measure hl).aestronglyMeasurable]
  simpa only [integral_smul_measure, smul_eq_mul] using
    integral_mono_measure hl (Eventually.of_forall hn) hi

end FirstJump.Estimates
