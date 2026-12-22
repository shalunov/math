module

public import PriceFieldAverage
public import PriceRealLimit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Joint exact real prices from joint approximate prices. -/

public section
open scoped ENNReal Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T A B : Type*} [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]

/-- A Borel field of real prices at the exact limiting cost. The approximate
prices cover increasing scores, and at every pair the final score is
eventually bounded above by that increasing sequence. No choice of optimal
primal plans enters this theorem. -/
theorem exists_jointly_measurable_exact_real_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμf : ∀ t, IsFiniteMeasure (μ t)) (hνf : ∀ t, IsFiniteMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (w : ℕ → T → A → B → ℝ) (q : T → A → B → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hmono : ∀ t x y, Monotone (fun n => w n t x y))
    (hq : ∀ t x y, q t x y ≤ W) (hevent : ∀ t x y, ∀ᶠ n in atTop, q t x y ≤ w n t x y)
    (v : T → ℝ)
    (happ : ∀ n : ℕ, ∃ (f : T × A → ℝ) (g : T × B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ W) ∧ (∀ z, 0 ≤ g z ∧ g z ≤ W) ∧
      (∀ t x y, w n t x y ≤ f (t,x) + g (t,y)) ∧
      ∀ t, (∫ x, f (t,x) ∂μ t) + (∫ y, g (t,y) ∂ν t) ≤ v t + 1 / (n + 1)) :
    ∃ (F : T × A → ℝ) (G : T × B → ℝ), Measurable F ∧ Measurable G ∧
      (∀ z, 0 ≤ F z ∧ F z ≤ W) ∧ (∀ z, 0 ≤ G z ∧ G z ≤ W) ∧
      (∀ t x y, q t x y ≤ F (t,x) + G (t,y)) ∧
      ∀ t, (∫ x, F (t,x) ∂μ t) + (∫ y, G (t,y) ∂ν t) ≤ v t := by
  classical
  choose f g hf hg hfbd hgbd hcov hcost using happ
  let ρ : T → Measure (A ⊕ B) := fun t => priceReference (μ t) (ν t)
  have hρf (t : T) : IsFiniteMeasure (ρ t) := by
    have := hμf t
    have := hνf t
    change IsFiniteMeasure (priceReference (μ t) (ν t))
    infer_instance
  have hρ (S : Set (A ⊕ B)) (hS : MeasurableSet S) : Measurable (fun t => (ρ t).real S) := by
    have hL : MeasurableSet (Sum.inl ⁻¹' S) := measurable_inl hS
    have hR : MeasurableSet (Sum.inr ⁻¹' S) := measurable_inr hS
    have hEq (t : T) : (ρ t).real S =
        (μ t).real (Sum.inl ⁻¹' S) + (ν t).real (Sum.inr ⁻¹' S) := by
      have := hμf t
      have := hνf t
      change (priceReference (μ t) (ν t)).real S = _
      rw [priceReference, measureReal_add_apply]
      simp only [measureReal_def, Measure.map_apply measurable_inl hS, Measure.map_apply measurable_inr hS]
    simp_rw [hEq]
    exact (hμ _ hL).add (hν _ hR)
  let U : ℕ → T × (A ⊕ B) → ℝ := fun n z =>
    Sum.elim (fun x => f n (z.1,x)) (fun y => g n (z.1,y)) z.2
  have hU (n : ℕ) : Measurable (U n) := by
    have hm := ((hf n).sumElim (hg n)).comp (MeasurableEquiv.prodSumDistrib T A B).measurable
    convert hm using 1
    funext z
    rcases z with ⟨t, x | y⟩ <;> rfl
  have hUbd (n : ℕ) (z : T × (A ⊕ B)) : 0 ≤ U n z ∧ U n z ≤ W := by
    rcases z with ⟨t, x | y⟩
    · exact hfbd n (t,x)
    · exact hgbd n (t,y)
  obtain ⟨c, hcm, htail, hae⟩ := exists_borel_midpoint_averages_ae_limit ρ hρf hρ U hU W hW hUbd
  let V : ℕ → T × (A ⊕ B) → ℝ := fun n z => MidpointCode.eval U (c n z.1) z
  have hV (n : ℕ) : Measurable (V n) := measurable_midpoint_eval_at_code U hU (c n) (hcm n)
  have hVbd (n : ℕ) (z : T × (A ⊕ B)) : 0 ≤ V n z ∧ V n z ≤ W :=
    MidpointCode.eval_bounds U W hUbd (c n z.1) z
  have hVgood (n : ℕ) (t : T) :
      (∀ x y, w n t x y ≤ V n (t, Sum.inl x) + V n (t, Sum.inr y)) ∧
      (∫ z, V n (t,z) ∂ρ t) ≤ v t + 1 / (n+1) := by
    have := hρf t
    have := hμf t
    have := hνf t
    let P : Set (T × (A ⊕ B) → ℝ) := {u | Measurable u ∧
      (∀ z, 0 ≤ u z ∧ u z ≤ W) ∧
      (∀ x y, w n t x y ≤ u (t, Sum.inl x) + u (t, Sum.inr y)) ∧
      (∫ z, u (t,z) ∂ρ t) ≤ v t + 1 / (n+1)}
    have hP (j : ℕ) (hj : n ≤ j) : U j ∈ P := by
      refine ⟨hU j, hUbd j, fun x y => (hmono t x y hj).trans (hcov j t x y), ?_⟩
      change (∫ z, U j (t,z) ∂priceReference (μ t) (ν t)) ≤ _
      have hJ := integral_priceReference (μ t) (ν t) ((hU j).comp measurable_prodMk_left)
        (fun z => hUbd j (t,z))
      exact hJ.trans_le ((hcost j t).trans (add_le_add_right (Nat.one_div_le_one_div hj) (v t)))
    have hmid (u : T × (A ⊕ B) → ℝ) (hu : u ∈ P)
        (z : T × (A ⊕ B) → ℝ) (hz : z ∈ P) :
        (fun x => (u x + z x) / 2) ∈ P := by
      obtain ⟨hUm, hUb, hUc, hUv⟩ := hu
      obtain ⟨hZm, hZb, hZc, hZv⟩ := hz
      have hI (r : T × (A ⊕ B) → ℝ) (hm : Measurable r)
          (hb : ∀ z, 0 ≤ r z ∧ r z ≤ W) : Integrable (fun x => r (t,x)) (ρ t) := by
        refine Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable W
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hb (t,x)).1]
        exact (hb (t,x)).2
      refine ⟨(hUm.add hZm).div_const _, (fun r => ?_), (fun x y => ?_), ?_⟩
      · constructor <;> linarith [(hUb r).1, (hUb r).2, (hZb r).1, (hZb r).2]
      · linarith [hUc x y, hZc x y]
      · rw [integral_div, integral_add (hI _ hUm hUb) (hI _ hZm hZb)]
        linarith
    have h := MidpointCode.eval_mem_of_tail U P hP hmid (htail n t)
    exact ⟨h.2.2.1, h.2.2.2⟩
  let F : ℕ → T × A → ℝ := fun n z => V n (z.1, Sum.inl z.2)
  let G : ℕ → T × B → ℝ := fun n z => V n (z.1, Sum.inr z.2)
  have hF (n : ℕ) : Measurable (F n) :=
    (hV n).comp (measurable_fst.prodMk (measurable_inl.comp measurable_snd))
  have hG (n : ℕ) : Measurable (G n) :=
    (hV n).comp (measurable_fst.prodMk (measurable_inr.comp measurable_snd))
  have hconvA (t : T) : ∀ᵐ x ∂μ t, ∃ a, Tendsto (fun n => F n (t,x)) atTop (𝓝 a) := by
    have hE : MeasurableSet {z : A ⊕ B | ∃ a, Tendsto (fun n => V n (t,z)) atTop (𝓝 a)} :=
      measurableSet_exists_tendsto (fun n => (hV n).comp measurable_prodMk_left)
    have hle : (μ t).map Sum.inl ≤ ρ t := Measure.le_add_right le_rfl
    exact (ae_map_iff measurable_inl.aemeasurable hE).mp ((hae t).filter_mono (ae_mono hle))
  have hconvB (t : T) : ∀ᵐ x ∂ν t, ∃ a, Tendsto (fun n => G n (t,x)) atTop (𝓝 a) := by
    have hE : MeasurableSet {z : A ⊕ B | ∃ a, Tendsto (fun n => V n (t,z)) atTop (𝓝 a)} :=
      measurableSet_exists_tendsto (fun n => (hV n).comp measurable_prodMk_left)
    have hle : (ν t).map Sum.inr ≤ ρ t := by
      change (ν t).map Sum.inr ≤ priceReference (μ t) (ν t)
      rw [priceReference, add_comm]
      exact Measure.le_add_right le_rfl
    exact (ae_map_iff measurable_inr.aemeasurable hE).mp ((hae t).filter_mono (ae_mono hle))
  refine exists_jointly_measurable_repaired_price_limit μ ν hμf hνf F G hF hG W hW
    (fun n z => hVbd n _) (fun n z => hVbd n _) hconvA hconvB q hq
    (fun t x y => (hevent t x y).mono fun n h => h.trans ((hVgood n t).1 x y))
    v (fun n => 1 / (n+1)) tendsto_one_div_add_atTop_nhds_zero_nat ?_
  intro t n
  have := hρf t
  have := hμf t
  have := hνf t
  change (∫ x, V n (t, Sum.inl x) ∂μ t) + (∫ y, V n (t, Sum.inr y) ∂ν t) ≤ _
  have hJ := integral_priceReference (μ t) (ν t) ((hV n).comp measurable_prodMk_left)
    (fun z => hVbd n (t,z))
  exact hJ.symm.trans_le (hVgood n t).2

end InvariantsUniversality.Transport.FiniteObservable

