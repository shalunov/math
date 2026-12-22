module

public import PriceFieldExactCompact
import CompactAttainment
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Fin

/-! Exact jointly Borel prices for increasing compact unions. -/

public section
open scoped ENNReal BigOperators Classical
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T A B R : Type*} [MeasurableSpace T] [MetricSpace A] [MetricSpace B]
  [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- Finite levels that are increasing countable unions of upper-measurable
compact approximants admit jointly Borel pointwise integer prices at the
exact Borel supremum. The level list need not be nested across labels.
Only the individual closed approximants have attaining primal plans. -/
theorem exists_borel_compact_union_exact_integer_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (K : ℕ → T → R → Set (A × B))
    (hclosed : ∀ n t j, IsClosed (K n t j))
    (hK : ∀ n j U, IsOpen U → MeasurableSet {t | K n t j ⊆ U})
    (hmonoK : ∀ t j, Monotone (fun n => K n t j)) :
    ∃ (v : T → ℝ) (f : T × A → ℤ) (g : T × B → ℤ),
      Measurable v ∧ Measurable f ∧ Measurable g ∧
      (∀ t x, 0 ≤ f (t, x) ∧ f (t, x) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t y, 0 ≤ g (t, y) ∧ g (t, y) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t x y, (∑ j, if (x, y) ∈ ⋃ n, K n t j then (1 : ℤ) else 0) ≤
        f (t,x) + g (t,y)) ∧
      (∀ t, (∫ x, (f (t,x) : ℝ) ∂μ t) + (∫ y, (g (t,y) : ℝ) ∂ν t) = v t) ∧
      ∀ t, IsLUB {u : ℝ | ∃ γ : Measure (A × B),
        γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        (∑ j, γ.real (⋃ n, K n t j)) = u} (v t) := by
  classical
  let J : T → R → Set (A × B) := fun t j => ⋃ n, K n t j
  have hJ (t : T) (j : R) : MeasurableSet (J t j) :=
    MeasurableSet.iUnion fun n => (hclosed n t j).measurableSet
  have hsub (n : ℕ) (t : T) (j : R) : K n t j ⊆ J t j := subset_iUnion (fun n => K n t j) n
  let W := Fintype.card R
  let w : ℕ → T → A → B → ℝ := fun n t x y => ∑ j, if (x, y) ∈ K n t j then 1 else 0
  let q : T → A → B → ℝ := fun t x y => ∑ j, if (x, y) ∈ J t j then 1 else 0
  let wZ : T → A → B → ℤ := fun t x y => ∑ j, if (x, y) ∈ J t j then 1 else 0
  have hwcast (t : T) (x : A) (y : B) : ((wZ t x y : ℤ) : ℝ) = q t x y := by
    simp only [wZ, q, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hwb (t : T) (x : A) (y : B) : q t x y ≤ (W : ℝ) := by
    calc
      _ ≤ ∑ _j : R, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        by_cases h : (x, y) ∈ J t j <;> simp [h]
      _ = _ := by simp [W]
  have hmono (t : T) (x : A) (y : B) : Monotone (fun n => w n t x y) := by
    intro n m hnm
    apply Finset.sum_le_sum
    intro j _
    by_cases h : (x,y) ∈ K n t j
    · simp [h, hmonoK t j hnm h]
    · simp only [ite_eq_right h]
      split <;> simp
  have hwn (n : ℕ) (t : T) (x : A) (y : B) : w n t x y ≤ q t x y := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : (x,y) ∈ K n t j
    · simp [h, hsub n t j h]
    · simp only [ite_eq_right h]
      split <;> simp
  have hevent (t : T) (x : A) (y : B) : ∀ᶠ n in atTop, q t x y ≤ w n t x y := by
    have hj (j : R) : ∀ᶠ n in atTop, (x,y) ∈ J t j → (x,y) ∈ K n t j := by
      by_cases h : (x,y) ∈ J t j
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
        exact (eventually_ge_atTop n).mono fun m hm _ => hmonoK t j hm hn
      · exact Eventually.of_forall fun _ H => (h H).elim
    filter_upwards [eventually_all.2 hj] with n hn
    apply Finset.sum_le_sum
    intro j _
    by_cases h : (x,y) ∈ J t j
    · simp [h, hn j h]
    · simp only [ite_eq_right h]
      split <;> simp
  let hstage n := exists_borel_compact_exact_integer_prices μ ν hμp hνp hμ hν
    (K n) (hclosed n) (hK n)
  choose v₀ f₀ g₀ hv₀ hf₀ hg₀ hf₀bd hg₀bd hcover₀ hcost₀ hprimal using hstage
  have hv₀b (n : ℕ) (t : T) : v₀ n t ≤ (W : ℝ) := by
    obtain ⟨γ, hx, _, hγv, _⟩ := hprimal n t
    have : IsProbabilityMeasure (γ.map Prod.fst) := hx ▸ hμp t
    have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    rw [← hγv]
    calc
      _ ≤ ∑ _j : R, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        simpa [measureReal_def] using
          (measureReal_mono (μ := γ) (subset_univ (K n t j)))
      _ = _ := by simp [W]
  let v : T → ℝ := fun t => ⨆ n, v₀ n t
  have hv : Measurable v := Measurable.iSup hv₀
  have hvle (n : ℕ) (t : T) : v₀ n t ≤ v t :=
    le_ciSup ⟨(W : ℝ), by rintro _ ⟨m, rfl⟩; exact hv₀b m t⟩ n
  have hμf (t : T) : IsFiniteMeasure (μ t) := by
    have := hμp t
    infer_instance
  have hνf (t : T) : IsFiniteMeasure (ν t) := by
    have := hνp t
    infer_instance
  have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
  have hreal (n : ℕ) : ∃ (f : T × A → ℝ) (g : T × B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ (W : ℝ)) ∧ (∀ z, 0 ≤ g z ∧ g z ≤ (W : ℝ)) ∧
      (∀ t x y, w n t x y ≤ f (t,x) + g (t,y)) ∧
      ∀ t, (∫ x, f (t,x) ∂μ t) + (∫ y, g (t,y) ∂ν t) ≤ v t + 1 / (n+1) := by
    refine ⟨fun z => (f₀ n z : ℝ), fun z => (g₀ n z : ℝ), hcoe.comp (hf₀ n),
      hcoe.comp (hg₀ n), ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, x⟩
      have h : 0 ≤ f₀ n (t,x) ∧ f₀ n (t,x) ≤ (W : ℤ) := hf₀bd n t x
      change 0 ≤ (f₀ n (t,x) : ℝ) ∧ (f₀ n (t,x) : ℝ) ≤ (W : ℝ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · rintro ⟨t, y⟩
      have h : 0 ≤ g₀ n (t,y) ∧ g₀ n (t,y) ≤ (W : ℤ) := hg₀bd n t y
      change 0 ≤ (g₀ n (t,y) : ℝ) ∧ (g₀ n (t,y) : ℝ) ≤ (W : ℝ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · intro t x y
      have hcast := Int.cast_le (R := ℝ).mpr (hcover₀ n t x y)
      simpa only [w, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] using hcast
    · intro t
      change (∫ x, (f₀ n (t,x) : ℝ) ∂μ t) + (∫ y, (g₀ n (t,y) : ℝ) ∂ν t) ≤ _
      rw [hcost₀ n t]
      exact (hvle n t).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨F, G, hF, hG, hFbd, hGbd, hcov, hcost⟩ :=
    exists_jointly_measurable_exact_real_prices μ ν hμf hνf hμ hν
      w q W (Nat.cast_nonneg _) hmono hwb hevent v hreal
  let f : T × A → ℤ := fun z => rightRound 0 (F z)
  let g : T × B → ℤ := fun z => leftRound 0 (G z)
  have hround (s : ℝ) (t : T) (x : A) (y : B) :
      wZ t x y ≤ rightRound s (F (t,x)) + leftRound s (G (t,y)) := by
    rw [add_comm]
    apply round_cover
    rw [hwcast, add_comm]
    exact hcov t x y
  have hf0 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (z : T × A) :
      0 ≤ rightRound s (F z) ∧ rightRound s (F z) ≤ (W : ℤ) :=
    right_bounds _ _ _ hs.1 hs.2 (hFbd z).1 (by simpa using (hFbd z).2)
  have hg0 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (z : T × B) :
      0 ≤ leftRound s (G z) ∧ leftRound s (G z) ≤ (W : ℤ) :=
    left_bounds _ _ _ hs.1 hs.2 (hGbd z).1 (by simpa using (hGbd z).2)

  have hlower (t : T) {u : A → ℝ} {z : B → ℝ} (hu : Integrable u (μ t))
      (hz : Integrable z (ν t)) (hc : ∀ x y, q t x y ≤ u x + z y) :
      v t ≤ (∫ x, u x ∂μ t) + (∫ y, z y ∂ν t) := by
    apply ciSup_le
    intro n
    obtain ⟨γ, hx, hy, hγv, _⟩ := hprimal n t
    have := hμf t
    have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
    rw [← hγv]
    exact closedLevel_weak_dual (μ t) (ν t) γ hx hy (K n t)
      (fun j => (hclosed n t j).measurableSet) hu hz
      (fun x y => (hwn n t x y).trans (hc x y))
  have hFI (t : T) : Integrable (fun x => F (t,x)) (μ t) := by
    have := hμf t
    refine Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable W
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFbd (t,x)).1]
    exact (hFbd (t,x)).2
  have hGI (t : T) : Integrable (fun y => G (t,y)) (ν t) := by
    have := hνf t
    refine Integrable.of_bound (hG.comp measurable_prodMk_left).aestronglyMeasurable W
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hGbd (t,y)).1]
    exact (hGbd (t,y)).2
  refine ⟨v, f, g, hv, measurable_fixed_rightRound hF 0, measurable_fixed_leftRound hG 0,
    (fun t x => hf0 0 ⟨le_rfl, zero_lt_one⟩ (t,x)),
    (fun t y => hg0 0 ⟨le_rfl, zero_lt_one⟩ (t,y)), hround 0, ?_, ?_⟩
  · intro t
    have := hμf t
    have := hνf t
    have heq : (∫ x, F (t,x) ∂μ t) + (∫ y, G (t,y) ∂ν t) = v t :=
      le_antisymm (hcost t) (hlower t (hFI t) (hGI t) (hcov t))
    have hlow (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
        v t ≤ thresholdPriceCost (μ t) (ν t) (fun x => F (t,x)) (fun y => G (t,y)) s := by
      have hFI' : Integrable (fun x => (rightRound s (F (t,x)) : ℝ)) (μ t) := by
        refine Integrable.of_bound (hcoe.comp
          (measurable_fixed_rightRound (hF.comp measurable_prodMk_left) s)).aestronglyMeasurable W
          (Eventually.of_forall fun x => ?_)
        have h : 0 ≤ (rightRound s (F (t,x)) : ℝ) := by exact_mod_cast (hf0 s hs (t,x)).1
        rw [Real.norm_eq_abs, abs_of_nonneg h]
        exact_mod_cast (hf0 s hs (t,x)).2
      have hGI' : Integrable (fun y => (leftRound s (G (t,y)) : ℝ)) (ν t) := by
        refine Integrable.of_bound (hcoe.comp
          (measurable_fixed_leftRound (hG.comp measurable_prodMk_left) s)).aestronglyMeasurable W
          (Eventually.of_forall fun y => ?_)
        have h : 0 ≤ (leftRound s (G (t,y)) : ℝ) := by exact_mod_cast (hg0 s hs (t,y)).1
        rw [Real.norm_eq_abs, abs_of_nonneg h]
        exact_mod_cast (hg0 s hs (t,y)).2
      apply hlower t hFI' hGI'
      intro x y
      have hcast := Int.cast_le (R := ℝ).mpr (hround s t x y)
      simpa only [Int.cast_add, hwcast] using hcast
    exact threshold_zero_cost_of_exact_price (μ t) (ν t) W
      (fun x => F (t,x)) (fun y => G (t,y)) (hF.comp measurable_prodMk_left)
      (hG.comp measurable_prodMk_left) (fun x => hFbd (t,x)) (fun y => hGbd (t,y)) (v t) heq hlow
  · intro t
    refine ⟨?_, ?_⟩
    · rintro _ ⟨γ, hx, hy, rfl⟩
      have := hμf t
      have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
      exact (closedLevel_weak_dual (μ t) (ν t) γ hx hy (J t) (hJ t)
        (hFI t) (hGI t) (hcov t)).trans (hcost t)
    · intro b hb
      apply ciSup_le
      intro n
      obtain ⟨γ, hx, hy, hγv, _⟩ := hprimal n t
      have := hμf t
      have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
      refine hγv.symm.trans_le ((Finset.sum_le_sum fun j _ => measureReal_mono (hsub n t j)).trans ?_)
      exact hb ⟨γ, hx, hy, rfl⟩

/-- Edition VII `sp:field` in its bounded integer-score form. The positive level `j+1` is
encoded by `j<w`. The value is the least upper bound
of the actual expected scores, with no final primal attainment asserted. -/
theorem exists_borel_compact_superlevel_optimal_integer_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (W : ℕ) (w : T → A × B → ℤ)
    (hw : ∀ t z, 0 ≤ w t z ∧ w t z ≤ (W : ℤ))
    (K : ℕ → T → Fin W → Set (A × B))
    (hclosed : ∀ n t j, IsClosed (K n t j))
    (hK : ∀ n j U, IsOpen U → MeasurableSet {t | K n t j ⊆ U})
    (hmonoK : ∀ t j, Monotone (fun n => K n t j))
    (hlevel : ∀ t (j : Fin W), (⋃ n, K n t j) = {z | ((j : ℕ) : ℤ) < w t z}) :
    ∃ (v : T → ℝ) (f : T × A → ℤ) (g : T × B → ℤ),
      Measurable v ∧ Measurable f ∧ Measurable g ∧
      (∀ t x, 0 ≤ f (t, x) ∧ f (t, x) ≤ (W : ℤ)) ∧
      (∀ t y, 0 ≤ g (t, y) ∧ g (t, y) ≤ (W : ℤ)) ∧
      (∀ t x y, w t (x,y) ≤ f (t,x) + g (t,y)) ∧
      (∀ t, (∫ x, (f (t,x) : ℝ) ∂μ t) + (∫ y, (g (t,y) : ℝ) ∂ν t) = v t) ∧
      ∀ t, IsLUB {u : ℝ | ∃ γ : Measure (A × B),
        γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        (∫ z, (w t z : ℝ) ∂γ) = u} (v t) := by
  classical
  let J : T → Fin W → Set (A × B) := fun t j => ⋃ n, K n t j
  have hJ (t : T) (j : Fin W) : MeasurableSet (J t j) :=
    MeasurableSet.iUnion fun n => (hclosed n t j).measurableSet
  have hrepr (t : T) (z : A × B) :
      (∑ j : Fin W, if z ∈ J t j then (1 : ℤ) else 0) = w t z := by
    have htoNat := Int.toNat_of_nonneg (hw t z).1
    have hNatW : (w t z).toNat ≤ W := by exact_mod_cast htoNat.trans_le (hw t z).2
    have hb (j : Fin W) : z ∈ J t j ↔ (j : ℕ) < (w t z).toNat := by
      change z ∈ ⋃ n, K n t j ↔ _
      rw [hlevel]
      change ((j : ℕ) : ℤ) < w t z ↔ _
      rw [← htoNat]
      exact Int.ofNat_lt
    simp_rw [hb]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hNatW, htoNat]
  have hscore (t : T) (γ : Measure (A × B)) [IsFiniteMeasure γ] :
      (∑ j : Fin W, γ.real (J t j)) = ∫ z, (w t z : ℝ) ∂γ := by
    let p : Fin W → A × B → ℝ := fun j => (J t j).indicator fun _ => 1
    have hp (j : Fin W) : Integrable (p j) γ := (integrable_const 1).indicator (hJ t j)
    calc
      _ = ∑ j : Fin W, ∫ z, p j z ∂γ :=
        Finset.sum_congr rfl fun j _ => (integral_indicator_one (hJ t j)).symm
      _ = ∫ z, ∑ j : Fin W, p j z ∂γ :=
        (integral_finsetSum _ (fun j _ => hp j)).symm
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        have h := congrArg (fun k : ℤ => (k : ℝ)) (hrepr t z)
        simpa only [p, Set.indicator_apply, Int.cast_sum, Int.cast_ite, Int.cast_one,
          Int.cast_zero] using h
  obtain ⟨v, f, g, hv, hf, hg, hfb, hgb, hc, hcost, hvLUB⟩ :=
    exists_borel_compact_union_exact_integer_prices μ ν hμp hνp hμ hν K hclosed hK hmonoK
  refine ⟨v, f, g, hv, hf, hg, (fun t x => by simpa using hfb t x),
    (fun t y => by simpa using hgb t y), (fun t x y => (hrepr t (x,y)).symm.trans_le (hc t x y)),
    hcost, fun t => ?_⟩
  have hs : {u : ℝ | ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
      (∫ z, (w t z : ℝ) ∂γ) = u} =
      {u : ℝ | ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
      (∑ j : Fin W, γ.real (J t j)) = u} := by
    ext u
    constructor <;> rintro ⟨γ, hx, hy, H⟩
    · have := hμp t
      have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
      exact ⟨γ, hx, hy, (hscore t γ).trans H⟩
    · have := hμp t
      have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
      exact ⟨γ, hx, hy, (hscore t γ).symm.trans H⟩
  rw [hs]
  exact hvLUB t

end InvariantsUniversality.Transport.FiniteObservable

