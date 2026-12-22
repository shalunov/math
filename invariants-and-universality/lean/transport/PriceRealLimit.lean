module

public import PriceMidpoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PriceScalarLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite marginal price limits: use the actual disjoint union, and repair
each exceptional null marginal strip separately. -/

public section
open scoped ENNReal Topology
open Filter Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The direct-sum reference measure on the disjoint two marginals. -/
@[expose] noncomputable def priceReference (μ : Measure A) (ν : Measure B) : Measure (A ⊕ B) :=
  μ.map Sum.inl + ν.map Sum.inr

instance (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (priceReference μ ν) := by
  unfold priceReference
  infer_instance

theorem integral_priceReference (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {U : A ⊕ B → ℝ} (hU : Measurable U) {W : ℝ}
    (hubd : ∀ z, 0 ≤ U z ∧ U z ≤ W) :
    (∫ z, U z ∂priceReference μ ν) =
      (∫ x, U (Sum.inl x) ∂μ) + (∫ y, U (Sum.inr y) ∂ν) := by
  have hnorm (z : A ⊕ B) : ‖U z‖ ≤ W := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hubd z).1]
    exact (hubd z).2
  have hl : Integrable U (μ.map Sum.inl) :=
    Integrable.of_bound hU.aestronglyMeasurable W (Eventually.of_forall hnorm)
  have hr : Integrable U (ν.map Sum.inr) :=
    Integrable.of_bound hU.aestronglyMeasurable W (Eventually.of_forall hnorm)
  rw [priceReference, integral_add_measure hl hr,
    integral_map measurable_inl.aemeasurable hl.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hr.aestronglyMeasurable]

/-- Pointwise feasibility of bounded real prices survives a near-optimal
sequence for increasing scores, with a Borel null-strip repair.
The input scores need not otherwise be measurable for this limit argument.
The assertion is for fixed marginals; no parameter-uniform selection is used. -/
theorem exists_real_price_limit (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (w : ℕ → A → B → ℝ) (q : A → B → ℝ) (W v : ℝ) (hW : 0 ≤ W)
    (hmono : ∀ x y, Monotone (fun n => w n x y))
    (hq : ∀ x y, q x y ≤ W) (hevent : ∀ x y, ∀ᶠ n in atTop, q x y ≤ w n x y)
    (happ : ∀ n : ℕ, ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ W) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ W) ∧
      (∀ x y, w n x y ≤ f x + g y) ∧
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ v + 1 / (n + 1)) :
    ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ W) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ W) ∧
      (∀ x y, q x y ≤ f x + g y) ∧ (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ v := by
  classical
  let ρ := priceReference μ ν
  let F := Lp ℝ 2 ρ
  let C : ℕ → Set F := fun n => {u | ∃ (U : A ⊕ B → ℝ) (hlp : MemLp U 2 ρ),
    Measurable U ∧ (∀ z, 0 ≤ U z ∧ U z ≤ W) ∧
      (∀ x y, w n x y ≤ U (Sum.inl x) + U (Sum.inr y)) ∧
      (∫ z, U z ∂ρ) ≤ v + 1 / (n + 1) ∧ hlp.toLp U = u}
  have hnorm (U : A ⊕ B → ℝ) (h : ∀ z, 0 ≤ U z ∧ U z ≤ W) (z : A ⊕ B) :
      ‖U z‖ ≤ W := by
    rw [Real.norm_eq_abs, abs_of_nonneg (h z).1]
    exact (h z).2
  have hmem (U : A ⊕ B → ℝ) (hU : Measurable U) (h : ∀ z, 0 ≤ U z ∧ U z ≤ W) : MemLp U 2 ρ :=
    MemLp.of_bound hU.aestronglyMeasurable W (Eventually.of_forall (hnorm U h))
  have hC : Antitone C := by
    intro i j hij u hu
    obtain ⟨U, huLp, hU, hUbd, hcov, hcost, hEq⟩ := hu
    exact ⟨U, huLp, hU, hUbd, (fun x y => (hmono x y hij).trans (hcov x y)),
      hcost.trans (add_le_add_right (Nat.one_div_le_one_div hij) v), hEq⟩
  have hmid (n : ℕ) (u : F) (hu : u ∈ C n) (t : F) (ht : t ∈ C n) :
      (1 / 2 : ℝ) • (u + t) ∈ C n := by
    obtain ⟨U, hULp, hU, hUbd, hUcov, hUcost, rfl⟩ := hu
    obtain ⟨T, hTLp, hT, hTbd, hTcov, hTcost, rfl⟩ := ht
    let V : A ⊕ B → ℝ := (1 / 2 : ℝ) • (U + T)
    have hV : Measurable V := (hU.add hT).const_smul (1 / 2 : ℝ)
    have hVbd (z : A ⊕ B) : 0 ≤ V z ∧ V z ≤ W := by
      change 0 ≤ (1 / 2 : ℝ) * (U z + T z) ∧ (1 / 2 : ℝ) * (U z + T z) ≤ W
      constructor <;> linarith [(hUbd z).1, (hUbd z).2, (hTbd z).1, (hTbd z).2]
    refine ⟨V, hmem V hV hVbd, hV, hVbd, ?_, ?_, ?_⟩
    · intro x y
      change w n x y ≤ (1 / 2 : ℝ) * (U (Sum.inl x) + T (Sum.inl x)) +
        (1 / 2 : ℝ) * (U (Sum.inr y) + T (Sum.inr y))
      linarith [hUcov x y, hTcov x y]
    · have hUi : Integrable U ρ :=
        Integrable.of_bound hU.aestronglyMeasurable W (Eventually.of_forall (hnorm U hUbd))
      have hTi : Integrable T ρ :=
        Integrable.of_bound hT.aestronglyMeasurable W (Eventually.of_forall (hnorm T hTbd))
      change (∫ z, (1 / 2 : ℝ) • (U z + T z) ∂ρ) ≤ _
      rw [integral_smul, integral_add hUi hTi]
      change (1 / 2 : ℝ) * ((∫ z, U z ∂ρ) + (∫ z, T z ∂ρ)) ≤ _
      linarith
    · exact (MemLp.toLp_const_smul (1 / 2 : ℝ) (hULp.add hTLp)).trans
        (congrArg ((1 / 2 : ℝ) • ·) (MemLp.toLp_add hULp hTLp))
  let b : ℝ := (measureUnivNNReal ρ : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * W
  have hb0 : 0 ≤ b := by positivity
  have hb (n : ℕ) : ∃ u ∈ C n, ‖u‖ ^ 2 ≤ b ^ 2 := by
    obtain ⟨f, g, hf, hg, hfbd, hgbd, hcov, hcost⟩ := happ n
    let U : A ⊕ B → ℝ := Sum.elim f g
    have hU : Measurable U := hf.sumElim hg
    have hUbd (z : A ⊕ B) : 0 ≤ U z ∧ U z ≤ W := by
      cases z with
      | inl x => exact hfbd x
      | inr y => exact hgbd y
    let hu := hmem U hU hUbd
    refine ⟨hu.toLp U, ⟨U, hu, hU, hUbd, hcov, ?_, rfl⟩, ?_⟩
    · rw [integral_priceReference μ ν hU hUbd]
      exact hcost
    · have hae : ∀ᵐ z ∂ρ, ‖hu.toLp U z‖ ≤ W :=
        hu.coeFn_toLp.mono fun z hz => hz.symm ▸ hnorm U hUbd z
      have hB := Lp.norm_le_of_ae_bound hW hae
      exact pow_le_pow_left₀ (norm_nonneg _) hB 2
  obtain ⟨u, p, hu, hlim⟩ := exists_convergent_midpoint_choices (scalarLp_parallelogram (ρ := ρ)) C hC hmid (b ^ 2) hb
  choose U hULp hU hUbd hUcov hUcost hUeq using hu
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have haeU : ∀ᵐ z ∂ρ, Tendsto (fun n => U (s n) z) atTop (𝓝 (p z)) := by
    have heq (n : ℕ) : ∀ᵐ z ∂ρ, u (s n) z = U (s n) z := by
      rw [← hUeq (s n)]
      exact (hULp (s n)).coeFn_toLp
    filter_upwards [ae_all_iff.2 heq, hae] with z hz h
    exact h.congr hz
  let bad : Set (A ⊕ B) := toMeasurable ρ {z | ¬ Tendsto (fun n => U (s n) z) atTop (𝓝 (p z))}
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbad0 : ρ bad = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp haeU
  have hgood (z : A ⊕ B) (hz : z ∉ bad) :
      Tendsto (fun n => U (s n) z) atTop (𝓝 (p z)) := by
    by_contra hn
    exact hz (subset_toMeasurable _ _ hn)
  let V : A ⊕ B → ℝ := fun z => if z ∈ bad then W else p z
  have hV : Measurable V := measurable_const.piecewise hbad (Lp.stronglyMeasurable p).measurable
  have hVbd (z : A ⊕ B) : 0 ≤ V z ∧ V z ≤ W := by
    by_cases hz : z ∈ bad
    · simp [V, hz, hW]
    · have h := hgood z hz
      simpa [V, hz] using
        And.intro (ge_of_tendsto' h (fun n => (hUbd (s n) z).1))
          (le_of_tendsto' h (fun n => (hUbd (s n) z).2))
  have hVcov (x : A) (y : B) : q x y ≤ V (Sum.inl x) + V (Sum.inr y) := by
    by_cases hx : Sum.inl x ∈ bad
    · have hy := (hVbd (Sum.inr y)).1
      simp only [V, hx, ite_true] at hy ⊢
      linarith [hq x y]
    · by_cases hy : Sum.inr y ∈ bad
      · have hx' := (hVbd (Sum.inl x)).1
        simp only [V, hx, hy, ite_false, ite_true] at hx' ⊢
        linarith [hq x y]
      · have hw := hs.tendsto_atTop.eventually (hevent x y)
        simp only [V, hx, hy, ite_false]
        exact ge_of_tendsto ((hgood _ hx).add (hgood _ hy))
          (hw.mono fun n hn => hn.trans (hUcov (s n) x y))
  have hVlim : ∀ᵐ z ∂ρ, Tendsto (fun n => U (s n) z) atTop (𝓝 (V z)) := by
    have hb' : ∀ᵐ z ∂ρ, z ∉ bad := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hbad0
    filter_upwards [hb'] with z hz
    simpa [V, hz] using hgood z hz
  have hInt := tendsto_integral_of_dominated_convergence (fun _ : A ⊕ B => W)
    (fun n => (hU (s n)).aestronglyMeasurable) (integrable_const W)
    (fun n => Eventually.of_forall (hnorm _ (hUbd (s n)))) hVlim
  have hnLim : Tendsto (fun n : ℕ => v + 1 / ((s n : ℝ) + 1)) atTop (𝓝 v) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := v)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
  refine ⟨fun x => V (Sum.inl x), fun y => V (Sum.inr y), hV.comp measurable_inl,
    hV.comp measurable_inr, fun x => hVbd _, fun y => hVbd _, hVcov, ?_⟩
  rw [← integral_priceReference μ ν hV hVbd]
  exact le_of_tendsto_of_tendsto' hInt hnLim (fun n => hUcost (s n))

end InvariantsUniversality.Transport.FiniteObservable

