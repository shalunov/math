module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import CompactAttainment
public import PriceRealLimit
public import PriceThreshold
public import QuotaCoupling
public import SharpRepairOneControl
public import SharpRepairFrontierSharp
public import SharpRepairFrontierFractional
import all SharpRepairFrontierFractional
import all SharpRepairPhysicalAccount
import all CompactAttainment
import all SharpRepairFrontierSharp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
public section
open scoped ENNReal BigOperators Classical
open Filter Set MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

/-- For fixed finite marginal budgets, if pointwise bounded measurable integer
covers approach a cost from above, a pointwise cover realizes cost at most
that value. No topology, support regularity, or measurability of the score
is needed for this closure step. -/
theorem exists_integer_price_at_limit {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : A → B → ℤ) (W : ℕ) (v : ℝ)
    (hw : ∀ x y, w x y ≤ (W : ℤ))
    (happ : ∀ ε > (0 : ℝ), ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) ≤ v + ε) :
    ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) ≤ v := by
  have happ' (n : ℕ) : ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℝ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℝ)) ∧
      (∀ x y, (w x y : ℝ) ≤ f x + g y) ∧ (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ v + 1 / (n + 1) := by
    obtain ⟨f, g, hf, hg, hfbd, hgbd, hcov, hcost⟩ := happ (1 / (n + 1)) (by positivity)
    have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
    refine ⟨fun x => (f x : ℝ), fun y => (g y : ℝ), hcoe.comp hf, hcoe.comp hg, ?_, ?_, ?_, hcost⟩
    · intro x
      constructor
      · change (0 : ℝ) ≤ (f x : ℝ)
        exact_mod_cast (hfbd x).1
      · change (f x : ℝ) ≤ (W : ℝ)
        exact_mod_cast (hfbd x).2
    · intro y
      constructor
      · change (0 : ℝ) ≤ (g y : ℝ)
        exact_mod_cast (hgbd y).1
      · change (g y : ℝ) ≤ (W : ℝ)
        exact_mod_cast (hgbd y).2
    · intro x y
      change (w x y : ℝ) ≤ (f x : ℝ) + (g y : ℝ)
      exact_mod_cast hcov x y
  obtain ⟨F, G, hF, hG, hFbd, hGbd, hcov, hcost⟩ :=
    exists_real_price_limit μ ν (fun _ x y => (w x y : ℝ)) (fun x y => (w x y : ℝ)) W v
      (Nat.cast_nonneg _) (fun _ _ => monotone_const) (fun x y => by exact_mod_cast hw x y)
      (fun _ _ => Eventually.of_forall fun _ => le_rfl) happ'
  obtain ⟨t, _, hf, hg, hfbd, hgbd, hround, hn⟩ :=
    exists_measurable_bounded_integer_cover_le μ ν w W F G hF hG hFbd hGbd hcov
  exact ⟨fun x => rightRound t (F x), fun y => leftRound t (G y), hf, hg, hfbd, hgbd, hround,
    hn.trans hcost⟩

private theorem bounded_int_price_integrable {D : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsFiniteMeasure ρ] (W : ℕ) (q : D → ℤ) (hq : Measurable q)
    (hbd : ∀ z, 0 ≤ q z ∧ q z ≤ (W : ℤ)) : Integrable (fun z => (q z : ℝ)) ρ := by
  have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
  refine Integrable.of_bound (hcoe.comp hq).aestronglyMeasurable W (ae_of_all _ fun z => ?_)
  have h0 : 0 ≤ (q z : ℝ) := by exact_mod_cast (hbd z).1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact_mod_cast (hbd z).2

section Compact

variable {A B R : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- Finite closed levels on a compact metric product: the exact probability
primal maximum equals an attained minimum of bounded Borel integer prices
covering every physical pair. -/
theorem exists_compact_closed_level_optimal_integer_prices (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B)) (hK : ∀ j, IsClosed (K j)) :
    ∃ (γ : Measure (A × B)) (f : A → ℤ) (g : B → ℤ), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ j, σ.real (K j)) ≤ ∑ j, γ.real (K j)) ∧
      Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (Fintype.card R : ℤ)) ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ (Fintype.card R : ℤ)) ∧
      (∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℤ) else 0) ≤ f x + g y) ∧
      ((∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) = ∑ j, γ.real (K j)) ∧
      IsLeast (compactIntegerPriceCosts μ ν K) (∑ j, γ.real (K j)) := by
  obtain ⟨γ, hx, hy, hmax, happ, hweak⟩ := compact_closed_level_primal_and_price_inf μ ν K hK
  let w : A → B → ℤ := fun x y => ∑ j, if (x, y) ∈ K j then 1 else 0
  let W := Fintype.card R
  have hw (x : A) (y : B) : w x y ≤ (W : ℤ) := by
    exact (Finset.sum_le_sum fun j _ => by by_cases h : (x, y) ∈ K j <;> simp [h]).trans_eq
      (show (∑ _j : R, (1 : ℤ)) = (W : ℤ) by simp [W])
  obtain ⟨f, g, hf, hg, hfbd, hgbd, hcover, hcost⟩ :=
    exists_integer_price_at_limit μ ν w W (∑ j, γ.real (K j)) hw happ
  have hweak' (i : A → ℤ) (j : B → ℤ) (hi : Measurable i) (hj : Measurable j)
      (hibd : ∀ x, 0 ≤ i x ∧ i x ≤ (W : ℤ)) (hjbd : ∀ y, 0 ≤ j y ∧ j y ≤ (W : ℤ))
      (hij : ∀ x y, w x y ≤ i x + j y) :
      (∑ k, γ.real (K k)) ≤ (∫ x, (i x : ℝ) ∂μ) + (∫ y, (j y : ℝ) ∂ν) := by
    refine hweak _ _ (bounded_int_price_integrable μ W i hi hibd)
      (bounded_int_price_integrable ν W j hj hjbd) (fun x y => ?_)
    have hcast := Int.cast_le (R := ℝ).mpr (hij x y)
    simp only [w, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] at hcast
    exact hcast
  have heq := le_antisymm hcost (hweak' f g hf hg hfbd hgbd hcover)
  refine ⟨γ, f, g, hx, hy, hmax, hf, hg, hfbd, hgbd, hcover, heq, ?_, ?_⟩
  · exact ⟨f, g, hf, hg, hfbd, hgbd, hcover, heq⟩
  · rintro _ ⟨i, j, hi, hj, hibd, hjbd, hij, rfl⟩
    exact hweak' i j hi hj hibd hjbd hij

end Compact

end InvariantsUniversality.Transport.FiniteObservable


public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory

open InvariantsUniversality.Transport.FiniteObservable InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.Capacity

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]

/-- A monotone real capacity on a compact metric space, continuous from
below on arbitrary increasing sets and from above on decreasing compact
sets, is inner capacitable on every analytic set. The increasing
continuity assumption is intentionally not restricted to Borel sets. -/
theorem analytic_capacity_inner_compact
    (C : Set Z → ℝ) (hmono : Monotone C)
    (hup : ∀ S : ℕ → Set Z, Monotone S → IsLUB (range (fun n => C (S n))) (C (⋃ n, S n)))
    (hdown : ∀ K : ℕ → Set Z, Antitone K → (∀ n, IsCompact (K n)) →
      IsGLB (range (fun n => C (K n))) (C (⋂ n, K n)))
    {E : Set Z} (hE : AnalyticSet E) :
    IsLUB {v : ℝ | ∃ K ⊆ E, IsCompact K ∧ C K = v} (C E) := by
  constructor
  · rintro _ ⟨K,hK,_,rfl⟩
    exact hmono hK
  · intro b hb
    by_contra! hlt
    rw [AnalyticSet] at hE
    rcases hE with rfl | ⟨f,hf,rfl⟩
    · exact hlt.not_ge (hb ⟨∅,subset_rfl,isCompact_empty,rfl⟩)
    obtain ⟨r,hbr,hr⟩ := exists_between hlt
    let S := {D : Set (ℕ → ℕ) // r < C (f '' D)}
    have h0 : r < C (f '' univ) := by simpa only [image_univ] using hr
    have hstep (i : ℕ) (p : S) : ∃ m : ℕ, r < C (f '' (p.val ∩ {a | a i ≤ m})) := by
      let H (m : ℕ) := f '' (p.val ∩ {a | a i ≤ m})
      have hH : Monotone H := by
        intro j k hjk
        apply image_mono
        exact fun a ha => ⟨ha.1,ha.2.trans hjk⟩
      have hEq : (⋃ m, H m) = f '' p.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨_,a,ha,rfl⟩ := mem_iUnion.mp hx
          exact ⟨a,ha.1,rfl⟩
        · rintro ⟨a,ha,rfl⟩
          exact mem_iUnion.mpr ⟨a i,a,⟨ha,(show a i ≤ a i from le_rfl)⟩,rfl⟩
      by_contra! hbad
      have H₀ : C (⋃ m, H m) ≤ r := (hup H hH).2 (by
        rintro _ ⟨i,rfl⟩
        exact hbad i)
      rw [hEq] at H₀
      exact p.property.not_ge H₀
    choose m hm using hstep
    let D : ℕ → S := Nat.rec ⟨univ,h0⟩
      (fun i p => ⟨p.val ∩ {a | a i ≤ m i p},hm i p⟩)
    have hD : Antitone (fun n => (D n).val) :=
      antitone_nat_of_succ_le fun _ => inter_subset_left
    let K (n : ℕ) := closure (f '' (D n).val)
    have hK : Antitone K := fun _ _ hij => closure_mono (image_mono (hD hij))
    have hKc (n : ℕ) : IsCompact (K n) := isClosed_closure.isCompact
    let L : Set Z := ⋂ n, K n
    have hLc : IsCompact L := (isClosed_iInter fun _ => isClosed_closure).isCompact
    have hL : L ⊆ range f := by
      intro x hx
      have hseq (n : ℕ) : ∃ a ∈ (D n).val, dist x (f a) < 1 / ((n : ℝ)+1) := by
        obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ :=
          Metric.mem_closure_iff.mp (mem_iInter.mp hx n) (1 / ((n : ℝ)+1)) (by positivity)
        exact ⟨a,ha,hd⟩
      choose a ha hdist using hseq
      let B (i : ℕ) : Set ℕ := Iic (m i (D i)) ∪ (fun n => a n i) '' Iic i
      have hBc (i : ℕ) : IsCompact (B i) :=
        ((finite_Iic _).union ((finite_Iic _).image _)).isCompact
      have hB : ∀ n, a n ∈ univ.pi B := by
        intro n i _
        by_cases hn : n ≤ i
        · exact Or.inr ⟨n,hn,rfl⟩
        · have hs : i+1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge hn)
          exact Or.inl ((hD hs (ha n)).2)
      obtain ⟨p,_,σ,hσ,hconv⟩ := (isCompact_univ_pi hBc).isSeqCompact hB
      have hfa : Tendsto (fun n => f (a n)) atTop (𝓝 x) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [dist_comm]
        exact (hdist n).le
      have hfconv : Tendsto (fun n => f (a (σ n))) atTop (𝓝 (f p)) :=
        (hf.tendsto p).comp hconv
      exact ⟨p,tendsto_nhds_unique hfconv (hfa.comp hσ.tendsto_atTop)⟩
    have hCL : r ≤ C L := (hdown K hK hKc).2 (by
      rintro _ ⟨n,rfl⟩
      exact (D n).property.le.trans (hmono subset_closure))
    exact hbr.not_ge ((hb ⟨L,hL,hLc,rfl⟩).trans' hCL)

section PriceCapacity

variable {A B R : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]

/-- The sections of one set of labelled point pairs. -/
@[expose] def priceLayer (E : Set ((A × B) × R)) (j : R) : Set (A × B) :=
  (fun z => (z,j)) ⁻¹' E

/-- The bounded integer-valued score on a pair, considered as a real. -/
@[expose] noncomputable def priceLayerScore (E : Set ((A × B) × R)) (x : A) (y : B) : ℝ :=
  ∑ j, if (x,y) ∈ priceLayer E j then 1 else 0

/-- Bounded Borel real price costs, with coverage at every point. -/
@[expose] def marginalCoverCosts (μ : Measure A) (ν : Measure B) (W : ℝ)
    (w : A → B → ℝ) : Set ℝ :=
  {v | ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ W) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ W) ∧
    (∀ x y, w x y ≤ f x + g y) ∧
    (∫ x, f x ∂μ) + (∫ y, g y ∂ν) = v}

/-- Hahn-type cover capacity on arbitrary sets of finitely labelled pairs. -/
@[expose] noncomputable def marginalCoverCapacity (μ : Measure A) (ν : Measure B)
    (E : Set ((A × B) × R)) : ℝ :=
  sInf (marginalCoverCosts μ ν (Fintype.card R) (priceLayerScore E))

omit [MeasurableSpace A] [MeasurableSpace B] in
private theorem priceLayerScore_le (E : Set ((A × B) × R)) (x : A) (y : B) :
    priceLayerScore E x y ≤ (Fintype.card R : ℝ) := by
  unfold priceLayerScore
  exact (Finset.sum_le_sum (g := fun _ : R => (1 : ℝ)) fun j _ => by
    split <;> norm_num).trans_eq (by simp)

omit [MeasurableSpace A] [MeasurableSpace B] in
private theorem priceLayerScore_mono {E F : Set ((A × B) × R)} (hEF : E ⊆ F) (x : A) (y : B) :
    priceLayerScore E x y ≤ priceLayerScore F x y := by
  unfold priceLayerScore
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : (x,y) ∈ priceLayer E j
  · have hf : (x,y) ∈ priceLayer F j := hEF h
    simp [h,hf]
  · simp only [h,ite_false]
    split <;> norm_num

private theorem marginalCoverCosts_bddBelow (μ : Measure A) (ν : Measure B)
    (W : ℝ) (w : A → B → ℝ) : BddBelow (marginalCoverCosts μ ν W w) := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,g,_,_,hf,hg,_,rfl⟩
  exact add_nonneg (integral_nonneg fun x => (hf x).1) (integral_nonneg fun y => (hg y).1)

private theorem marginalCoverCosts_nonempty (μ : Measure A) (ν : Measure B)
    (W : ℝ) (hW : 0 ≤ W) (w : A → B → ℝ) (hw : ∀ x y, w x y ≤ W) :
    (marginalCoverCosts μ ν W w).Nonempty := by
  refine ⟨_,fun _ => W,fun _ => 0,measurable_const,measurable_const,
    (fun _ => ⟨hW,le_rfl⟩),(fun _ => ⟨le_rfl,hW⟩),?_,rfl⟩
  simpa only [add_zero] using hw

/-- Countable upward continuity for the actual pointwise cover capacity.
No measurability assumption on the increasing sets is needed. -/
theorem marginalCoverCapacity_iUnion (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : ℕ → Set ((A × B) × R)) (hE : Monotone E) :
    IsLUB (range (fun n => marginalCoverCapacity μ ν (E n))) (marginalCoverCapacity μ ν (⋃ n, E n)) := by
  let W : ℝ := Fintype.card R
  have hW : 0 ≤ W := Nat.cast_nonneg _
  let q := priceLayerScore (⋃ n, E n)
  let w (n : ℕ) := priceLayerScore (E n)
  have hq : ∀ x y, q x y ≤ W := priceLayerScore_le _
  have hw (n : ℕ) : ∀ x y, w n x y ≤ W := priceLayerScore_le _
  have hm (x : A) (y : B) : Monotone (fun n => w n x y) :=
    fun _ _ h => priceLayerScore_mono (hE h) x y
  have hN (n : ℕ) : (marginalCoverCosts μ ν W (w n)).Nonempty :=
    marginalCoverCosts_nonempty μ ν W hW _ (hw n)
  have hB (n : ℕ) : BddBelow (marginalCoverCosts μ ν W (w n)) :=
    marginalCoverCosts_bddBelow μ ν W _
  have hevent (x : A) (y : B) : ∀ᶠ n in atTop, q x y ≤ w n x y := by
    have hj (j : R) : ∀ᶠ n in atTop, ((x,y),j) ∈ ⋃ n, E n → ((x,y),j) ∈ E n := by
      by_cases h : ((x,y),j) ∈ ⋃ n, E n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp h
        exact (eventually_ge_atTop n).mono fun m hm _ => hE hm hn
      · exact Eventually.of_forall fun _ H => (h H).elim
    filter_upwards [eventually_all.2 hj] with n hn
    apply Finset.sum_le_sum
    intro j _
    change (if ((x,y),j) ∈ ⋃ n, E n then (1 : ℝ) else 0) ≤
      (if ((x,y),j) ∈ E n then (1 : ℝ) else 0)
    by_cases h : ((x,y),j) ∈ ⋃ n, E n
    · rw [ite_eq_left h,ite_eq_left (hn j h)]
    · rw [ite_eq_right h]
      split <;> norm_num
  constructor
  · rintro _ ⟨n,rfl⟩
    apply le_csInf (marginalCoverCosts_nonempty μ ν W hW q hq)
    rintro _ ⟨f,g,hf,hg,hfb,hgb,hfg,rfl⟩
    exact csInf_le (hB n) ⟨f,g,hf,hg,hfb,hgb,fun x y =>
      (priceLayerScore_mono (subset_iUnion E n) x y).trans (hfg x y),rfl⟩
  · intro v hv
    have hnear (n : ℕ) : ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ W) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ W) ∧
      (∀ x y, w n x y ≤ f x + g y) ∧
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ v + 1 / (n+1) := by
      have H : sInf (marginalCoverCosts μ ν W (w n)) < v + 1 / (n+1) :=
        (hv (mem_range_self n)).trans_lt (lt_add_of_pos_right v (by positivity))
      obtain ⟨_,⟨f,g,hf,hg,hfb,hgb,hfg,rfl⟩,hb⟩ := exists_lt_of_csInf_lt (hN n) H
      exact ⟨f,g,hf,hg,hfb,hgb,hfg,hb.le⟩
    obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hc⟩ :=
      exists_real_price_limit μ ν w q W v hW hm hq hevent hnear
    exact (csInf_le (marginalCoverCosts_bddBelow μ ν W q) ⟨f,g,hf,hg,hfb,hgb,hfg,rfl⟩).trans hc

/-- The pointwise cover cost is always minimized by bounded Borel real prices,
even when the labelled set itself is arbitrary. -/
theorem marginalCoverCapacity_attained (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set ((A × B) × R)) :
    IsLeast (marginalCoverCosts μ ν (Fintype.card R) (priceLayerScore E))
      (marginalCoverCapacity μ ν E) := by
  let W : ℝ := Fintype.card R
  let w := priceLayerScore E
  let C := marginalCoverCosts μ ν W w
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hw : ∀ x y, w x y ≤ W := priceLayerScore_le E
  have hN := marginalCoverCosts_nonempty μ ν W hW w hw
  have hB := marginalCoverCosts_bddBelow μ ν W w
  have hnear (n : ℕ) : ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ W) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ W) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ sInf C + 1 / (n+1) := by
    have H : sInf C < sInf C + 1 / (n+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨f,g,hf,hg,hfb,hgb,hfg,rfl⟩,hb⟩ := exists_lt_of_csInf_lt hN H
    exact ⟨f,g,hf,hg,hfb,hgb,hfg,hb.le⟩
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hc⟩ :=
    exists_real_price_limit μ ν (fun _ => w) w W (sInf C) hW (fun _ _ => monotone_const) hw
      (fun _ _ => Eventually.of_forall fun _ => le_rfl) hnear
  have he : (∫ x, f x ∂μ) + (∫ y, g y ∂ν) = sInf C :=
    hc.antisymm (csInf_le hB ⟨f,g,hf,hg,hfb,hgb,hfg,rfl⟩)
  exact ⟨⟨f,g,hf,hg,hfb,hgb,hfg,he⟩,fun _ hv => csInf_le hB hv⟩

theorem marginalCoverCapacity_mono (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Monotone (fun E : Set ((A × B) × R) => marginalCoverCapacity μ ν E) := by
  intro E F hEf
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hc⟩ := (marginalCoverCapacity_attained μ ν F).1
  change marginalCoverCapacity μ ν E ≤ marginalCoverCapacity μ ν F
  rw [← hc]
  exact csInf_le (marginalCoverCosts_bddBelow μ ν _ _)
    ⟨f,g,hf,hg,hfb,hgb,fun x y => (priceLayerScore_mono hEf x y).trans (hfg x y),rfl⟩

end PriceCapacity

section CompactLayer

variable {X Y R : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [Fintype R]

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
private theorem layerScore_weak_capacity (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : Set ((X × Y) × R)) (hE : ∀ j, MeasurableSet (priceLayer E j)) (p : CompactQuotaLaw μ ν) :
    (∑ j, p.measure.real (priceLayer E j)) ≤ marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E := by
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hc⟩ := (marginalCoverCapacity_attained (μ : Measure X) (ν : Measure Y) E).1
  rw [← hc]
  have hfI : Integrable f (μ : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable (Fintype.card R)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb z).1]; exact (hfb z).2)
  have hgI : Integrable g (ν : Measure Y) :=
    Integrable.of_bound hg.aestronglyMeasurable (Fintype.card R)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb z).1]; exact (hgb z).2)
  exact closedLevel_weak_dual _ _ _ (compactQuotaLaw_map_fst p) (compactQuotaLaw_map_snd p) _
    hE hfI hgI hfg

section ClosedLayer

variable [TopologicalSpace R]

/-- On a closed labelled set, the cover capacity is the attained physical
value by the verified finite weighted closed-level theorem. -/
theorem marginalCoverCapacity_closed_attained (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : Set ((X × Y) × R)) (hE : IsClosed E) :
    ∃ p : CompactQuotaLaw μ ν,
      marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E = ∑ j, p.measure.real (priceLayer E j) := by
  have hK (j : R) : IsClosed (priceLayer E j) := hE.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨γ,f,g,hx,hy,_,hf,hg,hfb,hgb,hfg,hc,_⟩ :=
    exists_compact_closed_level_optimal_integer_prices (μ : Measure X) (ν : Measure Y) (priceLayer E) hK
  have hP : IsProbabilityMeasure (γ.map Prod.fst) := hx ▸ inferInstance
  have hγ : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  let p : CompactQuotaLaw μ ν :=
    ⟨⟨γ,hγ⟩,Subtype.ext hx,Subtype.ext hy⟩
  refine ⟨p,le_antisymm ?_ (layerScore_weak_capacity μ ν E (fun j => (hK j).measurableSet) p)⟩
  change marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E ≤ ∑ j, γ.real (priceLayer E j)
  rw [← hc]
  have hm := measurable_of_countable (fun z : ℤ => (z : ℝ))
  apply csInf_le (marginalCoverCosts_bddBelow (μ : Measure X) (ν : Measure Y) _ _)
  refine ⟨fun x => (f x : ℝ),fun y => (g y : ℝ),hm.comp hf,hm.comp hg,?_,?_,?_,rfl⟩
  · intro x
    change 0 ≤ (f x : ℝ) ∧ (f x : ℝ) ≤ (Fintype.card R : ℝ)
    exact ⟨by exact_mod_cast (hfb x).1,by exact_mod_cast (hfb x).2⟩
  · intro y
    change 0 ≤ (g y : ℝ) ∧ (g y : ℝ) ≤ (Fintype.card R : ℝ)
    exact ⟨by exact_mod_cast (hgb y).1,by exact_mod_cast (hgb y).2⟩
  · intro x y
    have H := Int.cast_le (R := ℝ).mpr (hfg x y)
    simpa only [priceLayerScore,Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_one] using H

/-- Downward continuity of cover capacity on decreasing compact labelled sets.
The common lower bound is realized at every stage by one physical coupling. -/
theorem marginalCoverCapacity_iInter_compact (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : ℕ → Set ((X × Y) × R)) (hE : Antitone E) (hEc : ∀ n, IsClosed (E n)) :
    IsGLB (range (fun n => marginalCoverCapacity (μ : Measure X) (ν : Measure Y) (E n)))
      (marginalCoverCapacity (μ : Measure X) (ν : Measure Y) (⋂ n, E n)) := by
  let C (F : Set ((X × Y) × R)) := marginalCoverCapacity (μ : Measure X) (ν : Measure Y) F
  have hmono : Monotone C := marginalCoverCapacity_mono _ _
  constructor
  · rintro _ ⟨n,rfl⟩
    exact hmono (iInter_subset E n)
  · intro b hb
    let V (n : ℕ) (p : CompactQuotaLaw μ ν) := ∑ j, p.measure.real (priceLayer (E n) j)
    let P (n : ℕ) : Set (CompactQuotaLaw μ ν) := {p | b ≤ V n p}
    have hK (n : ℕ) (j : R) : IsClosed (priceLayer (E n) j) :=
      (hEc n).preimage (continuous_id.prodMk continuous_const)
    have hP (n : ℕ) : IsClosed (P n) := by
      have H : UpperSemicontinuous (V n) :=
        upperSemicontinuous_sum fun j _ =>
          (probability_measureReal_closed_usc _ (hK n j)).comp continuous_subtype_val
      have h := (H.isOpen_preimage b).isClosed_compl
      convert h using 1
      ext p
      change (b ≤ V n p) ↔ ¬ V n p < b
      exact not_lt.symm
    have hPn (n : ℕ) : (P n).Nonempty := by
      obtain ⟨p,hp⟩ := marginalCoverCapacity_closed_attained μ ν (E n) (hEc n)
      exact ⟨p,(hb (mem_range_self n)).trans_eq hp⟩
    have hPa (n : ℕ) : P (n+1) ⊆ P n := by
      intro p hp
      exact hp.trans (Finset.sum_le_sum fun j _ =>
        measureReal_mono (preimage_mono (hE (Nat.le_succ n))))
    obtain ⟨p,hp⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed P hPa hPn (hP 0).isCompact hP
    have ht (j : R) : Tendsto (fun n => p.measure.real (priceLayer (E n) j)) atTop
        (𝓝 (p.measure.real (priceLayer (⋂ n, E n) j))) := by
      have H := tendsto_measure_iInter_atTop (μ := p.measure)
        (fun n => (hK n j).measurableSet.nullMeasurableSet)
        (fun n m h => preimage_mono (hE h))
        ⟨0,measure_ne_top p.measure _⟩
      have hpre : (⋂ n, priceLayer (E n) j) = priceLayer (⋂ n, E n) j := by
        simp only [priceLayer,preimage_iInter]
      rw [hpre] at H
      exact (ENNReal.continuousAt_toReal (measure_ne_top p.measure _)).tendsto.comp H
    have hb' : b ≤ ∑ j, p.measure.real (priceLayer (⋂ n, E n) j) :=
      ge_of_tendsto' (tendsto_finsetSum _ (fun j _ => ht j)) (fun n => show b ≤ V n p from mem_iInter.mp hp n)
    exact hb'.trans (layerScore_weak_capacity μ ν _ (fun j =>
      ((isClosed_iInter hEc).preimage (continuous_id.prodMk continuous_const)).measurableSet) p)

end ClosedLayer

variable [MetricSpace R] [CompactSpace R] [MeasurableSpace R] [BorelSpace R]
end CompactLayer
end InvariantsUniversality.Transport.Capacity
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {U : Type*} [MeasurableSpace U]

section CountableOptimization

set_option maxHeartbeats 2000000 in
/-- A single exact optimizer of the physical plan is constructed from
a cofinal list of physical witnesses, using only bounded total gain
and the finite no-shortcut depth. -/
theorem physical_repair_to_cofinal_optimum [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)] {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P₀ : PhysicalFeasiblePlan a b S)
    (T : ℕ → PhysicalFeasiblePlan a b S) (v : ℝ≥0∞)
    (hvt : v ≠ ⊤) (hUpper : ∀ P : PhysicalFeasiblePlan a b S, P.law univ ≤ v)
    (hCof : v ≤ ⨆ n, (T n).law univ) (hD : physicalRepairDepth S ≠ ⊤) :
    ∃ P : PhysicalFeasiblePlan a b S, P.law univ = v ∧
      (P.law.toSignedMeasure - P₀.law.toSignedMeasure).totalVariation univ ≤
        (2*physicalRepairDepth S+1) * (v-P₀.law univ) := by
  let d := physicalRepairDepth S
  let P : ℕ → PhysicalFeasiblePlan a b S :=
    Nat.rec P₀ (fun n p => (physicalRepairStep hS x₀ y₀ p (T n)).out)
  let E (n : ℕ) := physicalRepairStep hS x₀ y₀ (P n) (T n)
  have hOut (n : ℕ) : P (n+1) = (E n).out := rfl
  let π (n : ℕ) := (P n).law
  let F (n : ℕ) := pathForwardLaw (E n).bank
  let D (n : ℕ) := pathBackwardLaw (E n).bank
  let A (n : ℕ) := pathStartLaw (E n).bank
  let B (n : ℕ) := pathEndLaw (E n).bank
  let δ (n : ℕ) := A n univ
  have hFinZero : IsFiniteMeasure (π 0) := physicalSubplanFinite P₀
  have hδ (n : ℕ) : π (n+1) univ = π n univ + δ n :=
    (congrArg (fun j : PhysicalFeasiblePlan a b S => j.law univ) (hOut n)).trans (E n).mass
  have hUp (n : ℕ) : π n univ ≤ v := hUpper (P n)
  have hH : (∑' n, δ n) ≤ v - π 0 univ :=
    physical_path_increment_sum_le δ (fun n => π n univ) hδ v hUp (@measure_ne_top _ _ (π 0) hFinZero univ)
  have hDmass (n : ℕ) : D n univ ≤ d * δ n :=
    pathBank_backward_cap (E n).bank d (E n).cap
  have hFmass (n : ℕ) : F n univ = δ n + D n univ := by
    have h := congrArg (fun m : Measure X => m univ) (pathBank_boundary (E n).bank).1
    simpa only [Measure.fst_univ,Measure.add_apply] using h
  have hSumD : (Measure.sum D) univ ≤ d * (∑' n, δ n) := by
    rw [Measure.sum_apply _ MeasurableSet.univ,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hDmass
  have hSumF : (Measure.sum F) univ = (∑' n, δ n) + (Measure.sum D) univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hFmass]
    exact ENNReal.tsum_add
  have hVarMass : (Measure.sum F + Measure.sum D) univ ≤ (2*d+1) * (v-π 0 univ) := by
    rw [Measure.add_apply,hSumF]
    calc
      _ ≤ (∑' n, δ n) + d * (∑' n, δ n) + d * (∑' n, δ n) := by gcongr
      _ = (2*d+1) * (∑' n, δ n) := by ring
      _ ≤ _ := by gcongr
  have hvt' : v - π 0 univ < ⊤ := (tsub_le_self).trans_lt (lt_top_iff_ne_top.mpr hvt)
  have hFiniteCost : (2*d+1) * (v-π 0 univ) < ⊤ := by
    have h2 : (2 : ℝ≥0∞) < ⊤ := by simp
    have hOne : (1 : ℝ≥0∞) < ⊤ := by simp
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top h2 (lt_top_iff_ne_top.mpr hD),hOne⟩) hvt'
  let _ : IsFiniteMeasure (Measure.sum F) := ⟨(show (Measure.sum F) univ ≤ _ from
    (Measure.le_add_right (le_refl (Measure.sum F))) univ).trans_lt (hVarMass.trans_lt hFiniteCost)⟩
  have hLedger (n : ℕ) : π (n+1) + D n = π n + F n := by
    have he : π (n+1) = π n - D n + F n :=
      (congrArg PhysicalFeasiblePlan.law (hOut n)).trans (E n).physical
    rw [he]
    calc
      _ = (π n - D n + D n) + F n := by ac_rfl
      _ = _ := by
        let _ : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _ (E n).back
        rw [Measure.sub_add_cancel_of_le (E n).back]
  let ρ := π 0 + Measure.sum F - Measure.sum D
  obtain ⟨hFin,hA,hB,hRA,hRB,hRS,hRM⟩ := physical_ledger_converges (hπFin := hFinZero) π F D A B a b hLedger
    (fun n => (pathBank_boundary (E n).bank).1)
    (fun n => (pathBank_boundary (E n).bank).2)
    (fun n => (P n).first) (fun n => (P n).second) S P₀.carried (fun n => (E n).support)
  let r : PhysicalFeasiblePlan a b S := ⟨ρ,hRA,hRB,hRS⟩
  have hTot (n : ℕ) : π n univ = π 0 univ + ∑ i ∈ Finset.range n, δ i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδ,ih,Finset.sum_range_succ,add_assoc]
  have hMt (n : ℕ) : π n univ ≤ ρ univ := by
    rw [hTot,hRM]
    have hs := ENNReal.sum_le_tsum (f := δ) (Finset.range n)
    gcongr
  have hT (n : ℕ) : (T n).law univ ≤ π (n+1) univ := by
    rw [hδ,show δ n = (T n).law univ - π n univ from (E n).gain]
    by_cases hh : (T n).law univ ≤ π n univ
    · exact hh.trans (le_add_right le_rfl)
    · rw [add_comm,tsub_add_cancel_of_le (le_of_not_ge hh)]
  have hVlo : v ≤ ρ univ := hCof.trans (iSup_le fun n => (hT n).trans (hMt (n+1)))
  have hVhi : ρ univ ≤ v := hUpper r
  refine ⟨r,le_antisymm hVhi hVlo,?_⟩
  exact physical_ledger_total_variation (hπFin := hFinZero) hLedger _ hVarMass hFin

end CountableOptimization

#print axioms physical_repair_to_cofinal_optimum


theorem exists_cofinal_ennreal_list {T : Type*} (t₀ : T) (value : T → ℝ≥0∞)
    (hV : (⨆ t, value t) ≠ ⊤) :
    ∃ list : ℕ → T, (⨆ n, value (list n)) = ⨆ t, value t := by
  classical
  let v := ⨆ t, value t
  let f (q : ℚ) : T := if h : ∃ t, ENNReal.ofReal (q : ℝ) < value t then Classical.choose h else t₀
  let list (n : ℕ) : T := ((Encodable.decode (α := ℚ) n).map f).getD t₀
  refine ⟨list,le_antisymm (iSup_le (fun n => le_iSup value (list n))) ?_⟩
  by_contra! h
  let w := ⨆ n, value (list n)
  have hw : w ≠ ⊤ := ne_top_of_lt h
  have hs : w.toReal < v.toReal := (ENNReal.toReal_lt_toReal hw hV).mpr h
  obtain ⟨q,hqw,hqv⟩ := exists_rat_btwn hs
  have hqn : 0 ≤ (q : ℝ) := ENNReal.toReal_nonneg.trans hqw.le
  have hqwv : w < ENNReal.ofReal (q : ℝ) := by
    apply (ENNReal.toReal_lt_toReal hw ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hqn] using hqw
  have hqvv : ENNReal.ofReal (q : ℝ) < v := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hV).mp
    simpa only [ENNReal.toReal_ofReal hqn] using hqv
  have ht : ∃ t, ENNReal.ofReal (q : ℝ) < value t := lt_iSup_iff.mp hqvv
  have hf : ENNReal.ofReal (q : ℝ) < value (f q) := by
    simpa only [f,dite_eq_left ht] using Classical.choose_spec ht
  have he : list (Encodable.encode q) = f q := by simp [list,Encodable.encodek]
  apply (not_lt_of_ge (le_iSup (fun n => value (list n)) (Encodable.encode q)))
  rw [he]
  exact hqwv.trans hf

#print axioms exists_cofinal_ennreal_list

section UnqualifiedFiniteOptimum

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- The finite-depth upper bound in the sharp repair theorem for an
individual analytic relation and actual physical marginals. -/
theorem physical_repair_attains_global_optimum {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P₀ : PhysicalFeasiblePlan a b S) (hD : physicalRepairDepth S ≠ ⊤) :
    let v := ⨆ P : PhysicalFeasiblePlan a b S, P.law univ
    ∃ P : PhysicalFeasiblePlan a b S, P.law univ = v ∧
      (P.law.toSignedMeasure - P₀.law.toSignedMeasure).totalVariation univ ≤
        (2*physicalRepairDepth S+1) * (v-P₀.law univ) := by
  intro v
  have hV : v ≤ a univ := iSup_le (fun p => by
    have h := p.first univ
    rwa [Measure.fst_univ] at h)
  have hvt := ne_top_of_lt (hV.trans_lt (measure_lt_top a _))
  obtain ⟨T,hT⟩ := exists_cofinal_ennreal_list P₀ (fun P => P.law univ) hvt
  exact physical_repair_to_cofinal_optimum hS x₀ y₀ P₀ T v hvt
    (fun P => le_iSup (fun Q : PhysicalFeasiblePlan a b S => Q.law univ) P) hT.symm.le hD

end UnqualifiedFiniteOptimum

#print axioms physical_repair_attains_global_optimum

end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace InvariantsUniversality.Transport.SharpRepair

theorem analytic_image_under_Borel_map {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] {S : Set X} (hS : AnalyticSet S)
    {f : X → Z} (mf : Measurable f) : AnalyticSet (f '' S) := by
  obtain ⟨P,tP,hP,g,hg,he⟩ := analyticSet_iff_exists_polishSpace_range.mp hS
  let : TopologicalSpace P := tP
  let : PolishSpace P := hP
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  rw [← he,← image_univ,← image_comp]
  exact MeasurableSet.univ.analyticSet_image (mf.comp hg.measurable)

theorem physical_subplan_from_compact_image {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    {i : X → U} {j : Y → V} (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (μ : Measure X) (ν : Measure Y)
    (q : Measure (U×V)) [IsFiniteMeasure q] (qx : q.fst ≤ μ.map i) (qy : q.snd ≤ ν.map j)
    (S : Set (X×Y)) (J : Set (U×V)) (mJ : MeasurableSet J) (hJ : J ⊆ Prod.map i j '' S) :
    ∃ Q : Measure (X×Y), IsFiniteMeasure Q ∧ Q.fst ≤ μ ∧ Q.snd ≤ ν ∧
      (∀ᵐ z ∂Q, z ∈ S) ∧ Q univ = q J := by
  let W := q.restrict J
  let e := Prod.map i j
  have he : MeasurableEmbedding e := hi.prodMap hj
  let Q := W.comap e
  have hJrange : J ⊆ range e := hJ.trans (image_subset_range _ _)
  have ha : ∀ᵐ z ∂W, z ∈ range e := (ae_restrict_mem mJ).mono hJrange
  have hQ : Q.map e = W := (he.map_comap W).trans (Measure.restrict_eq_self_of_ae_mem ha)
  have hMass : Q univ = q J := by
    have hs := congrArg (fun m : Measure (U×V) => m univ) hQ
    rwa [he.map_apply,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hs
  have hX : Q.fst.map i = W.fst := by
    change (Q.map Prod.fst).map i = (W.map Prod.fst)
    rw [← hQ,Measure.map_map hi.measurable measurable_fst,Measure.map_map measurable_fst he.measurable]
    rfl
  have hY : Q.snd.map j = W.snd := by
    change (Q.map Prod.snd).map j = (W.map Prod.snd)
    rw [← hQ,Measure.map_map hj.measurable measurable_snd,Measure.map_map measurable_snd he.measurable]
    rfl
  refine ⟨Q,⟨hMass.trans_lt (measure_lt_top q _)⟩,?_,?_,?_,hMass⟩
  · intro A
    have hs := ((Measure.map_mono (Measure.restrict_le_self : W ≤ q) measurable_fst).trans qx)
      (i '' A)
    change W.fst (i '' A) ≤ _ at hs
    rw [← hX,hi.map_apply,hi.map_apply,hi.injective.preimage_image] at hs
    exact hs
  · intro B
    have hs := ((Measure.map_mono (Measure.restrict_le_self : W ≤ q) measurable_snd).trans qy)
      (j '' B)
    change W.snd (j '' B) ≤ _ at hs
    rw [← hY,hj.map_apply,hj.map_apply,hj.injective.preimage_image] at hs
    exact hs
  · have hs : ∀ᵐ z ∂Q.map e, z ∈ e '' S := by
      rw [hQ]
      exact (ae_restrict_mem mJ).mono hJ
    exact (he.ae_map_iff.mp hs).mono (fun _ h => (he.injective.mem_set_image).mp h)

#print axioms analytic_image_under_Borel_map
#print axioms physical_subplan_from_compact_image

end InvariantsUniversality.Transport.SharpRepair

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.ThresholdRounding

/-- Any upper bound for actual Analytic-carried subplans of two original
probability priors is an upper bound for the cost of a Borel cover of
every edge. This is the pointwise analytic strip conclusion, not merely
coverage modulo a chosen dominating law. -/
theorem pointwise_strips_of_analytic_subplan_upper_bound {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (X×Y)) (hS : AnalyticSet S) (v : ℝ≥0∞) (hv : v ≠ ∞)
    (hUpper : ∀ (p : Measure (X×Y)) [IsFiniteMeasure p],
      p.fst ≤ μ → p.snd ≤ ν → (∀ᵐ z ∂p, z ∈ S) → p univ ≤ v) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧ μ A+ν B ≤ v := by
  classical
  let C := ℕ → Bool
  let : MetricSpace C := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨i,mi,h₁⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨j,mj,h₂⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have hi := mi.measurableEmbedding h₁
  have hj := mj.measurableEmbedding h₂
  let S' : Set (C×C) := Prod.map i j '' S
  have hS' : AnalyticSet S' := analytic_image_under_Borel_map hS (mi.prodMap mj)
  let E : Set ((C×C)×Unit) := Prod.fst ⁻¹' S'
  have hE : AnalyticSet E := hS'.preimage continuous_fst
  let μ₀ : ProbabilityMeasure X := ⟨μ,inferInstance⟩
  let ν₀ : ProbabilityMeasure Y := ⟨ν,inferInstance⟩
  let u := μ₀.map i
  let w := ν₀.map j
  let cap := fun H : Set ((C×C)×Unit) =>
    marginalCoverCapacity (u : Measure C) (w : Measure C) H
  have hCapUpper : cap E ≤ v.toReal := by
    apply (analytic_capacity_inner_compact cap (marginalCoverCapacity_mono _ _)
      (marginalCoverCapacity_iUnion _ _) (fun K hK hKc =>
        marginalCoverCapacity_iInter_compact u w K hK (fun n => (hKc n).isClosed)) hE).2
    rintro t ⟨K,hKE,hKC,rfl⟩
    obtain ⟨q,hq⟩ := marginalCoverCapacity_closed_attained u w K hKC.isClosed
    have hJ : priceLayer K () ⊆ S' := fun z hz => hKE hz
    have hJC : IsClosed (priceLayer K ()) :=
      hKC.isClosed.preimage (continuous_id.prodMk continuous_const)
    have qX : q.measure.fst ≤ μ.map i := by
      change q.measure.map Prod.fst ≤ _
      rw [compactQuotaLaw_map_fst q, ProbabilityMeasure.toMeasure_map]
      exact le_rfl
    have qY : q.measure.snd ≤ ν.map j := by
      change q.measure.map Prod.snd ≤ _
      rw [compactQuotaLaw_map_snd q, ProbabilityMeasure.toMeasure_map]
      exact le_rfl
    obtain ⟨P,hfin,hx,hy,hPS,hP⟩ :=
      physical_subplan_from_compact_image hi hj μ ν q.measure qX qY S _ hJC.measurableSet hJ
    let _ := hfin
    change marginalCoverCapacity (u : Measure C) (w : Measure C) K ≤ _
    rw [hq]
    simp only [Fintype.sum_unique]
    exact ENNReal.toReal_mono hv (hP ▸ hUpper P hx hy hPS)
  obtain ⟨F,G,mF,mG,hF,hG,hFG,hIntegral⟩ :=
    (marginalCoverCapacity_attained (u : Measure C) (w : Measure C) E).1
  let b (x y : C) : ℤ := if (x,y) ∈ S' then 1 else 0
  have hfg (x y : C) : (b x y : ℝ) ≤ F x+G y := by
    have e : priceLayerScore E x y = (b x y : ℝ) := by
      simp [priceLayerScore,priceLayer,E,b]
    rw [← e]
    exact hFG x y
  have hFb (x : C) : 0 ≤ F x ∧ F x ≤ (1:ℕ) := by simpa using hF x
  have hGb (y : C) : 0 ≤ G y ∧ G y ≤ (1:ℕ) := by simpa using hG y
  obtain ⟨t,_,mf,mg,hf,hg,hfg',hc⟩ :=
    exists_measurable_bounded_integer_cover_le (u : Measure C) (w : Measure C)
      b 1 F G mF mG hFb hGb hfg
  let A : Set C := {x | rightRound t (F x) = 1}
  let B : Set C := {y | leftRound t (G y) = 1}
  have mA : MeasurableSet A := mf (measurableSet_singleton 1)
  have mB : MeasurableSet B := mg (measurableSet_singleton 1)
  have ihA : (fun x => (rightRound t (F x) : ℝ)) = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      change rightRound t (F x) = 1 at hx
      simp [hx]
    · rw [indicator_of_notMem hx]
      have h := hf x
      change rightRound t (F x) ≠ 1 at hx
      have hh : rightRound t (F x) = 0 := by omega
      simp [hh]
  have ihB : (fun y => (leftRound t (G y) : ℝ)) = B.indicator 1 := by
    funext y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      change leftRound t (G y) = 1 at hy
      simp [hy]
    · rw [indicator_of_notMem hy]
      have h := hg y
      change leftRound t (G y) ≠ 1 at hy
      have hh : leftRound t (G y) = 0 := by omega
      simp [hh]
  rw [ihA,ihB,integral_indicator_one mA,integral_indicator_one mB,hIntegral] at hc
  have hCost := hc.trans hCapUpper
  have hCov : S' ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) := by
    intro z hz
    have h1 := hfg' z.1 z.2
    change (if z ∈ S' then _ else _) ≤ _ at h1
    rw [ite_eq_left hz] at h1
    change (z.1 ∈ A ∧ z.2 ∈ univ) ∨ (z.1 ∈ univ ∧ z.2 ∈ B)
    simp only [mem_univ,and_true,true_and]
    change rightRound t (F z.1)=1 ∨ leftRound t (G z.2)=1
    have hX := hf z.1
    have hY := hg z.2
    omega
  refine ⟨i ⁻¹' A,j ⁻¹' B,mi mA,mj mB,?_,?_⟩
  · intro z hz
    exact hCov (mem_image_of_mem _ hz)
  · rw [← Measure.map_apply mi mA,← Measure.map_apply mj mB]
    change (u : Measure C) A + (w : Measure C) B ≤ _
    have hua := measure_ne_top (u : Measure C) A
    have hwb := measure_ne_top (w : Measure C) B
    apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hua,hwb⟩) hv).1
    rw [ENNReal.toReal_add hua hwb]
    exact hCost

#print axioms pointwise_strips_of_analytic_subplan_upper_bound

end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace InvariantsUniversality.Transport.SharpRepair

/-- The numerical repair assertion always quantifies both genuine priors
and every actual initial subplan. -/
def HasUniformSharpRepairFactor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (S : Set (X×Y)) (L : ℝ≥0∞) : Prop :=
  ∀ (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (P : PhysicalFeasiblePlan a b S),
    ∃ Q : PhysicalFeasiblePlan a b S,
      Q.law univ = (⨆ T : PhysicalFeasiblePlan a b S, T.law univ) ∧
      (Q.law.toSignedMeasure-P.law.toSignedMeasure).totalVariation univ ≤
        L*(Q.law univ-P.law univ)

theorem real_sharp_bound_from_actual_array {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (S : Set (X×Y)) (n : ℕ) (x : Fin (n+1) → X) (y : Fin (n+1) → Y)
    (hF : ∀ i, (x i,y i) ∈ S) (hB : ∀ i : Fin n, (x i.succ,y i.castSucc) ∈ S)
    (hNo : ∀ i j, i < j → (x i,y j) ∉ S)
    (L : ℝ≥0∞) (hLf : L ≠ ∞) (hL : HasUniformSharpRepairFactor S L) :
    2*(n : ℝ≥0∞)+1 ≤ L := by
  have hxI : Function.Injective x := by
    intro i j h
    by_contra! h'
    cases lt_or_gt_of_ne h' with
    | inl hij => exact hNo i j hij (h ▸ hF j)
    | inr hji => exact hNo j i hji (h.symm ▸ hF i)
  have hyI : Function.Injective y := by
    intro i j h
    by_contra! h'
    cases lt_or_gt_of_ne h' with
    | inl hij => exact hNo i j hij (h ▸ hF i)
    | inr hji => exact hNo j i hji (h.symm ▸ hF j)
  have mx := measurable_of_countable x
  have my := measurable_of_countable y
  have xE := mx.measurableEmbedding hxI
  have yE := my.measurableEmbedding hyI
  obtain ⟨lx,mlx,ex⟩ := xE.exists_measurable_extend measurable_id (fun _ => inferInstance)
  obtain ⟨ly,mly,ey⟩ := yE.exists_measurable_extend measurable_id (fun _ => inferInstance)
  have ex' (k : Fin (n+1)) : lx (x k) = k := congrFun ex k
  have ey' (k : Fin (n+1)) : ly (y k) = k := congrFun ey k
  let τ := Measure.dirac ()
  let ω := equalRankPrior n τ
  let Xf (u : Fin (n+1)×Unit) := x u.1
  let Yf (u : Fin (n+1)×Unit) := y u.1
  have mXf : Measurable Xf := mx.comp measurable_fst
  have mYf : Measurable Yf := my.comp measurable_fst
  let a := ω.map Xf
  let b := ω.map Yf
  let _ : IsProbabilityMeasure ω := equalRankPrior_probability n τ
  let _ : IsProbabilityMeasure a := ⟨by
    rw [Measure.map_apply mXf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let _ : IsProbabilityMeasure b := ⟨by
    rw [Measure.map_apply mYf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let P₀ := frontierOldGraphLaw n τ
  let e := Prod.map Xf Yf
  have me : Measurable e := mXf.prodMap mYf
  let P := P₀.map e
  have hMarg (W : Measure ((Fin (n+1)×Unit) × (Fin (n+1)×Unit))) :
      (W.map e).fst = W.fst.map Xf ∧ (W.map e).snd = W.snd.map Yf := by
    constructor
    · calc
        _ = W.map (Xf ∘ Prod.fst) := Measure.fst_map_prodMk
          (mXf.comp measurable_fst) (mYf.comp measurable_snd)
        _ = _ := (Measure.map_map mXf measurable_fst).symm
    · calc
        _ = W.map (Yf ∘ Prod.snd) := Measure.snd_map_prodMk
          (mXf.comp measurable_fst) (mYf.comp measurable_snd)
        _ = _ := (Measure.map_map mYf measurable_snd).symm
  obtain ⟨hPX,hPY⟩ := frontierOldGraphLaw_marginals n τ
  have hPX' : P.fst ≤ a := (hMarg P₀).1.le.trans (Measure.map_mono hPX mXf)
  have hPY' : P.snd ≤ b := (hMarg P₀).2.le.trans (Measure.map_mono hPY mYf)
  have hOld : ∀ᵐ z ∂P₀, z ∈ adjacentBackwardCarrier n Prod.fst Prod.fst :=
    (frontierOldGraphLaw_carried n τ (fun _ _ => True) (fun _ => trivial)).mono (fun _ h => h.2.2)
  have hAdjB : ∀ᵐ z ∂P, z ∈ adjacentBackwardCarrier n lx ly := by
    apply (ae_map_iff me.aemeasurable (measurable_adjacent_backward mlx mly)).2
    apply hOld.mono
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.1 hz
    apply mem_iUnion.2
    refine ⟨k,?_⟩
    change lx (x z.1.1) = k.succ ∧ ly (y z.2.1) = k.castSucc
    rw [ex',ey']
    exact hk
  have hpR : ∀ᵐ z ∂P, z ∈ S := by
    let U : Set (X×Y) := ⋃ k : Fin n, {(x k.succ,y k.castSucc)}
    have hU : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_singleton _)
    have hUP : ∀ᵐ z ∂P, z ∈ U := by
      apply (ae_map_iff me.aemeasurable hU).2
      apply hOld.mono
      intro z hz
      obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      have hk' : z.1.1 = k.succ ∧ z.2.1 = k.castSucc := hk
      exact mem_iUnion.2 ⟨k,by change (x z.1.1,y z.2.1) = _; rw [hk'.1,hk'.2]⟩
    exact hUP.mono (by intro z hz; obtain ⟨k,rfl⟩ := mem_iUnion.1 hz; exact hB k)
  let old : PhysicalFeasiblePlan a b S := ⟨P,hPX',hPY',hpR⟩
  let D₀ := ω.map (fun u => (u,u))
  let D := D₀.map e
  obtain ⟨dX,dY,dVol,_⟩ := equalRankIdentityGraph n τ (fun _ _ => True) (fun _ => trivial)
  change D₀.fst = ω at dX
  change D₀.snd = ω at dY
  have dX' : D.fst = a := (hMarg D₀).1.trans (congrArg (Measure.map Xf) dX)
  have dY' : D.snd = b := (hMarg D₀).2.trans (congrArg (Measure.map Yf) dY)
  have dR : ∀ᵐ z ∂D, z ∈ S := by
    let J : Set (X×Y) := ⋃ k : Fin (n+1), {(x k,y k)}
    have mJ : MeasurableSet J := MeasurableSet.iUnion (fun _ => measurableSet_singleton _)
    have mDiag : Measurable (fun u : Fin (n+1)×Unit => (u,u)) :=
      measurable_id.prodMk measurable_id
    have hJ : ∀ᵐ z ∂D, z ∈ J := by
      change ∀ᵐ z ∂D₀.map e, z ∈ J
      rw [show D₀ = _ from rfl,Measure.map_map me mDiag]
      exact (ae_map_iff (me.comp mDiag).aemeasurable mJ).2
        (Eventually.of_forall fun z => mem_iUnion.2 ⟨z.1,rfl⟩)
    exact hJ.mono (by intro z hz; obtain ⟨k,rfl⟩ := mem_iUnion.1 hz; exact hF k)
  let full : PhysicalFeasiblePlan a b S := ⟨D,dX'.le,dY'.le,dR⟩
  obtain ⟨Q,hQ,hCost⟩ := hL a b old
  have hD : D univ = 1 := by
    rw [Measure.map_apply me MeasurableSet.univ,preimage_univ,dVol]
  have hMassLo : 1 ≤ Q.law univ := hD.ge.trans ((le_iSup
    (fun T : PhysicalFeasiblePlan a b S => T.law univ) full).trans_eq hQ.symm)
  have hMassHi : Q.law univ ≤ 1 := by
    have h := Q.first univ
    rw [Measure.fst_univ] at h
    exact h.trans_eq (measure_univ (μ:=a))
  have hMass : Q.law univ = 1 := hMassHi.antisymm hMassLo
  have hRank : ∀ᵐ z ∂Q.law, ly z.2 ≤ lx z.1 := by
    have hxa : ∀ᵐ v ∂a, v ∈ range x :=
      (ae_map_iff mXf.aemeasurable xE.measurableSet_range).2
        (Eventually.of_forall (fun u => mem_range_self u.1))
    have hya : ∀ᵐ v ∂b, v ∈ range y :=
      (ae_map_iff mYf.aemeasurable yE.measurableSet_range).2
        (Eventually.of_forall (fun u => mem_range_self u.1))
    have hxa' : ∀ᵐ z ∂Q.law, z.1 ∈ range x :=
      ae_of_ae_map measurable_fst.aemeasurable (hxa.filter_mono (ae_mono Q.first))
    have hya' : ∀ᵐ z ∂Q.law, z.2 ∈ range y :=
      ae_of_ae_map measurable_snd.aemeasurable (hya.filter_mono (ae_mono Q.second))
    filter_upwards [hxa',hya',Q.carried] with z hx hy hz
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    rw [← hi,← hj,ex',ey']
    by_contra! h
    exact hNo i j h (by rw [hi,hj]; exact hz)
  have hCap (k : Fin n) :
      b.real (ly ⁻¹' forwardPrefix n k) ≤ a.real (lx ⁻¹' forwardPrefix n k) := by
    have hC : MeasurableSet (forwardPrefix n k) := (Set.toFinite _).measurableSet
    have he : Yf ⁻¹' (ly ⁻¹' forwardPrefix n k) =
        Xf ⁻¹' (lx ⁻¹' forwardPrefix n k) := by
      ext z
      change ly (y z.1) ∈ forwardPrefix n k ↔ lx (x z.1) ∈ forwardPrefix n k
      rw [ex',ey']
    change (ω.map Yf).real _ ≤ (ω.map Xf).real _
    apply le_of_eq
    rw [Measure.real_def,Measure.real_def,Measure.map_apply mYf (mly hC),
      Measure.map_apply mXf (mlx hC),he]
  let _ : IsFiniteMeasure P := physicalSubplanFinite old
  have hPmass : P.real univ = (n:ℝ)/((n:ℝ)+1) := by
    change (P₀.map e).real univ = _
    rw [Measure.real_def,Measure.map_apply me MeasurableSet.univ,preimage_univ]
    exact frontierOldGraphLaw_mass n τ
  have hVar := triangular_frontier_variation mlx mly a b P Q.law Q.first Q.second hRank
    hCap hPmass hAdjB
  have hGain : 0 < Q.law.real univ-P.real univ := by
    rw [Measure.real_def,hMass,ENNReal.toReal_one,hPmass]
    exact sub_pos.2 ((div_lt_one (by positivity : 0 < (n:ℝ)+1)).2 (by linarith))
  have hOldLe : P univ ≤ Q.law univ :=
    (le_iSup (fun T : PhysicalFeasiblePlan a b S => T.law univ) old).trans_eq hQ.symm
  have hCost' : (Q.law.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤
      L.toReal*(Q.law.real univ-P.real univ) := by
    change _ ≤ L * (Q.law univ-P univ) at hCost
    have hb : L * (Q.law univ - P univ) ≠ ∞ :=
      ENNReal.mul_ne_top hLf (ne_top_of_le_ne_top (measure_ne_top Q.law univ) tsub_le_self)
    have H := ENNReal.toReal_mono hb hCost
    rw [ENNReal.toReal_mul,ENNReal.toReal_sub_of_le hOldLe (measure_ne_top Q.law _)] at H
    exact H
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _),by simp⟩) hLf).1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)) (by simp),
    ENNReal.toReal_mul,ENNReal.toReal_natCast]
  norm_num
  exact le_of_mul_le_mul_right (hVar.trans hCost') hGain

#print axioms real_sharp_bound_from_actual_array

end InvariantsUniversality.Transport.SharpRepair

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y]

/-- The parameter is the actual pair of probability marginals, as a
subspace of the product of physical measure evaluation spaces. -/
abbrev ControlledProbabilityPairs (μ : Measure X) (ν : Measure Y) :=
  {p : Measure X × Measure Y //
    IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2 ∧ p.1 ≪ μ ∧ p.2 ≪ ν}

theorem sharp_repair_joint_optimizer_common_compacts
    (S : Set (X × Y)) (hS : AnalyticSet S) (hN : S.Nonempty)
    (hd : physicalRepairDepth S ≠ ⊤)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧
    ∃ sol : Kernel (ControlledProbabilityPairs μ ν) (X × Y),
      ∀ p, IsFiniteMeasure (sol p) ∧ (sol p).fst ≤ p.val.1 ∧ (sol p).snd ≤ p.val.2 ∧
        (∀ᵐ z ∂sol p, z ∈ ⋃ n, K n) ∧ (∀ᵐ z ∂sol p, z ∈ S) ∧
        ∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
          q.fst ≤ p.val.1 → q.snd ≤ p.val.2 → (∀ᵐ z ∂q, z ∈ S) → q univ ≤ sol p univ := by
  obtain ⟨z,hz⟩ := hN
  let P₀ : Measure (X × Y) := 0
  have hp : ∀ᵐ z ∂P₀, z ∈ S := by simp [P₀]
  obtain ⟨C,hC,_,_,⟨K,hK,hKC⟩,Q,hQ⟩ :=
    one_control_for_all_priors_exact S hS hd z.1 z.2 μ ν P₀ hp
  let f (p : ControlledProbabilityPairs μ ν) : ControlBudgetDomain μ ν P₀ :=
    by
      let _ := p.property.1
      let _ := p.property.2.1
      exact ⟨(p.val,false),inferInstance,inferInstance,p.property.2.2.1,p.property.2.2.2,
        fun h => by cases h⟩
  have mf : Measurable f :=
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  let V : Kernel (ControlledProbabilityPairs μ ν) (X × Y) :=
    ⟨fun p => Q (f p),Q.measurable.comp mf⟩
  refine ⟨K,hK,V,fun p => ?_⟩
  obtain ⟨hfin,hX,hY,hS',hac,hmax,_⟩ := hQ (f p)
  have hCae : ∀ᵐ z ∂C, z ∈ ⋃ n, K n := ae_iff.mpr hKC
  have hV : ∀ᵐ z ∂V p, z ∈ ⋃ n, K n := hac.ae_le hCae
  exact ⟨hfin,hX,hY,hV,hS',hmax⟩

#print axioms sharp_repair_joint_optimizer_common_compacts

end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

theorem sharp_factor_word_lower {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (S : Set (X×Y)) (L : ℝ≥0∞) (hLf : L ≠ ∞) (hL : HasUniformSharpRepairFactor S L)
    (p : List (X×Y)) (hp : IsAlternating (fun x y => (x,y) ∈ S) p)
    (hs : IsShortcutFree (fun x y => (x,y) ∈ S) p) :
    2*(((p.length-1):ℕ):ℝ≥0∞)+1 ≤ L := by
  let n := p.length-1
  have hn : n+1 = p.length := by
    have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
    dsimp [n]
    omega
  let f (i : Fin (n+1)) : X×Y := p.get (Fin.cast hn i)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hn
    · intro i h1 h2
      rw [List.getElem_ofFn]
      rfl
  have hF (i : Fin (n+1)) : ((f i).1,(f i).2) ∈ S :=
    hp.2.1 (f i) (hf ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hB (i : Fin n) : ((f i.succ).1,(f i.castSucc).2) ∈ S := by
    apply hp.2.2 ((f i.succ).1,(f i.castSucc).2)
    rw [← hf,pathBackward_ofFn]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hNo (i j : Fin (n+1)) (hij : i<j) : ((f i).1,(f j).2) ∉ S := by
    rw [← hf,isShortcutFree_iff_pairwise,List.pairwise_ofFn] at hs
    exact hs hij
  exact real_sharp_bound_from_actual_array S n (fun i => (f i).1) (fun i => (f i).2)
    hF hB hNo L hLf hL

theorem sharp_repair_factor_lower {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (S : Set (X×Y)) (hNe : S.Nonempty) (L : ℝ≥0∞) (hLf : L ≠ ∞)
    (hL : HasUniformSharpRepairFactor S L) :
    2*physicalRepairDepth S+1 ≤ L := by
  obtain ⟨z,hz⟩ := hNe
  have h1 : 1 ≤ L := by
    have h := real_sharp_bound_from_actual_array S 0 (fun _ => z.1) (fun _ => z.2)
      (fun _ => hz) (fun i => Fin.elim0 i) (by
        intro i j hij
        have e : j = i := Fin.ext (by
          have h1 := i.isLt
          have h2 := j.isLt
          omega)
        exact False.elim ((lt_irrefl i) (e ▸ hij)))
      L hLf hL
    simpa using h
  rw [physicalRepairDepth,ENNReal.mul_iSup,ENNReal.iSup_add]
  apply iSup_le
  intro p
  split_ifs with h
  · exact sharp_factor_word_lower S L hLf hL p h.1 h.2
  · simpa using h1

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y]

theorem sharp_repair_factor_iff_at_finite_price
    (S : Set (X×Y)) (hS : AnalyticSet S) (hNe : S.Nonempty) (L : ℝ≥0∞) (hLf : L ≠ ∞) :
    HasUniformSharpRepairFactor S L ↔ 2*physicalRepairDepth S+1 ≤ L := by
  refine ⟨sharp_repair_factor_lower S hNe L hLf,?_⟩
  intro hL
  have hd : physicalRepairDepth S ≠ ∞ := by
    intro hd
    rw [hd,ENNReal.mul_top (by simp),top_add] at hL
    exact hLf (top_le_iff.mp hL)
  intro a b _ _ P
  obtain ⟨z,hz⟩ := hNe
  obtain ⟨Q,hQ,hC⟩ := physical_repair_attains_global_optimum hS z.1 z.2 P hd
  rw [← hQ] at hC
  exact ⟨Q,hQ,hC.trans (mul_le_mul' hL le_rfl)⟩

theorem sharp_repair_attaining_pointwise_cover
    (S : Set (X×Y)) (hS : AnalyticSet S) (hNe : S.Nonempty) (hd : physicalRepairDepth S ≠ ∞)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧
      μ A+ν B = (⨆ T : PhysicalFeasiblePlan μ ν S, T.law univ) := by
  let P : PhysicalFeasiblePlan μ ν S := ⟨0,by rw [Measure.fst_zero]; exact Measure.zero_le _,
    by rw [Measure.snd_zero]; exact Measure.zero_le _,by simp⟩
  obtain ⟨z,hz⟩ := hNe
  obtain ⟨Q,hQ,_⟩ := physical_repair_attains_global_optimum hS z.1 z.2 P hd
  have hUp (q : Measure (X×Y)) [IsFiniteMeasure q]
      (hx : q.fst ≤ μ) (hy : q.snd ≤ ν) (hr : ∀ᵐ z ∂q, z ∈ S) : q univ ≤ Q.law univ :=
    (le_iSup (fun T : PhysicalFeasiblePlan μ ν S => T.law univ) ⟨q,hx,hy,hr⟩).trans_eq hQ.symm
  obtain ⟨A,B,mA,mB,hCov,hBound⟩ :=
    pointwise_strips_of_analytic_subplan_upper_bound μ ν S hS (Q.law univ)
      (measure_ne_top _ _) hUp
  have hc : ∀ᵐ z ∂Q.law, z.1 ∈ A ∨ z.2 ∈ B := Q.carried.mono (fun z hz => by
    rcases hCov hz with h|h
    · exact Or.inl h.1
    · exact Or.inr h.2)
  exact ⟨A,B,mA,mB,hCov,(hBound.antisymm (strip_cover_bounds_plan Q.law μ ν A B mA mB
    Q.first Q.second hc)).trans hQ⟩

/-- In the book's zero-availability situation the strips themselves
are marginal-null, not just null for one selected plan. -/
theorem analytic_physical_polar_covered_by_null_strips
    (S : Set (X×Y)) (hS : AnalyticSet S)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : ∀ (q : Measure (X×Y)) [IsFiniteMeasure q],
      q.fst ≤ μ → q.snd ≤ ν → (∀ᵐ z ∂q, z ∈ S) → q univ = 0) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
      μ A = 0 ∧ ν B = 0 ∧ S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) := by
  obtain ⟨A,B,hA,hB,hC,hZ⟩ :=
    pointwise_strips_of_analytic_subplan_upper_bound μ ν S hS 0 (by simp)
      (fun q _ hx hy hz => (h0 q hx hy hz).le)
  have h := le_antisymm hZ (show 0 ≤ _ from bot_le)
  exact ⟨A,B,hA,hB,((add_eq_zero.mp h).1),((add_eq_zero.mp h).2),hC⟩

/-- The printed sharp-repair theorem as one endpoint. Infinity of the depth
rules out every finite factor; it does not assert an optimizer at infinity.
The common compact carrier lies in the original realization of S. -/
theorem printed_sharp_repair_bound
    (S : Set (X×Y)) (hS : AnalyticSet S) (hNe : S.Nonempty) :
    (∀ L : ℝ≥0∞, L ≠ ∞ →
      (HasUniformSharpRepairFactor S L ↔ 2*physicalRepairDepth S+1 ≤ L)) ∧
    (physicalRepairDepth S ≠ ∞ →
      (∀ (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧
          S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) ∧
          μ A+ν B = (⨆ T : PhysicalFeasiblePlan μ ν S, T.law univ)) ∧
      (∀ (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        ∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧
        ∃ sol : Kernel (ControlledProbabilityPairs μ ν) (X × Y),
          ∀ p, IsFiniteMeasure (sol p) ∧ (sol p).fst ≤ p.val.1 ∧ (sol p).snd ≤ p.val.2 ∧
            (∀ᵐ z ∂sol p, z ∈ ⋃ n, K n) ∧ (∀ᵐ z ∂sol p, z ∈ S) ∧
            ∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
              q.fst ≤ p.val.1 → q.snd ≤ p.val.2 → (∀ᵐ z ∂q, z ∈ S) → q univ ≤ sol p univ)) :=
  ⟨sharp_repair_factor_iff_at_finite_price S hS hNe,fun hd =>
    ⟨fun μ ν _ _ => sharp_repair_attaining_pointwise_cover S hS hNe hd μ ν,
      fun μ ν _ _ => sharp_repair_joint_optimizer_common_compacts S hS hNe hd μ ν⟩⟩

#print axioms sharp_factor_word_lower
#print axioms sharp_repair_factor_lower
#print axioms sharp_repair_factor_iff_at_finite_price
#print axioms sharp_repair_attaining_pointwise_cover
#print axioms analytic_physical_polar_covered_by_null_strips
#print axioms printed_sharp_repair_bound

end InvariantsUniversality.Transport.SharpRepair
