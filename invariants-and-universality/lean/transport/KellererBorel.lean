module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ScheduleLusin
public import PriceRealLimit
public import CompactIntegerAttainment
public import QuotaCoupling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Analytic capacitability from the two countable continuity laws. -/

public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory

open InvariantsUniversality.Transport.FiniteObservable InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.MomentSchedule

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

/-- Exact bounded-Borel finite-level marginal dual: primal supremum of
actual coupling values equals the attained bounded pointwise real cover. -/
theorem bounded_borel_finite_level_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (E : Set ((X × Y) × R)) (hE : MeasurableSet E) :
    IsLUB (range (fun p : CompactQuotaLaw μ ν => ∑ j, p.measure.real (priceLayer E j)))
      (marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E) ∧
    IsLeast (marginalCoverCosts (μ : Measure X) (ν : Measure Y) (Fintype.card R) (priceLayerScore E))
      (marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E) := by
  let C (F : Set ((X × Y) × R)) := marginalCoverCapacity (μ : Measure X) (ν : Measure Y) F
  have hA := analytic_capacity_inner_compact C (marginalCoverCapacity_mono _ _)
    (marginalCoverCapacity_iUnion _ _) (fun K hK hKc =>
      marginalCoverCapacity_iInter_compact μ ν K hK (fun n => (hKc n).isClosed)) hE.analyticSet
  refine ⟨⟨?_,?_⟩,marginalCoverCapacity_attained _ _ E⟩
  · rintro _ ⟨p,rfl⟩
    exact layerScore_weak_capacity μ ν E (fun _ => measurable_id.prodMk measurable_const hE) p
  · intro b hb
    apply hA.2
    rintro _ ⟨K,hK,hKc,rfl⟩
    obtain ⟨p,hp⟩ := marginalCoverCapacity_closed_attained μ ν K hKc.isClosed
    exact hp.trans_le ((Finset.sum_le_sum fun j _ => measureReal_mono (preimage_mono hK)).trans
      (hb (mem_range_self p)))

end CompactLayer


section RealMarginal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pointwise Borel integrable marginal majorants of a real cost. -/
@[expose] def realMarginalMajorantCosts (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {v | ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
    Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
    (∀ x y, c (x,y) ≤ f x + g y) ∧
    (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = v}

/-- Pointwise Borel integrable marginal minorants of a real cost. -/
@[expose] def realMarginalMinorantCosts (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {v | ∃ (f : X → ℝ) (g : Y → ℝ), Measurable f ∧ Measurable g ∧
    Integrable f (μ : Measure X) ∧ Integrable g (ν : Measure Y) ∧
    (∀ x y, f x + g y ≤ c (x,y)) ∧
    (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = v}

private theorem realMarginalMajorant_weak
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {c : X × Y → ℝ}
    (p : CompactQuotaLaw μ ν) (hc : Integrable c p.measure) {v : ℝ}
    (hv : v ∈ realMarginalMajorantCosts μ ν c) : (∫ z, c z ∂p.measure) ≤ v := by
  obtain ⟨f,g,_,_,hf,hg,hcov,rfl⟩ := hv
  have hx := compactQuotaLaw_map_fst p
  have hy := compactQuotaLaw_map_snd p
  have hF : Integrable f (p.measure.map Prod.fst) := hx ▸ hf
  have hG : Integrable g (p.measure.map Prod.snd) := hy ▸ hg
  have hFp := hF.comp_measurable measurable_fst
  have hGp := hG.comp_measurable measurable_snd
  calc
    _ ≤ ∫ z, f z.1 + g z.2 ∂p.measure := integral_mono hc (hFp.add hGp) fun z => hcov z.1 z.2
    _ = _ := by
      have hsum : (∫ z, f z.1 + g z.2 ∂p.measure) =
          (∫ z, f z.1 ∂p.measure) + (∫ z, g z.2 ∂p.measure) := by
        simpa only [Function.comp_apply] using integral_add hFp hGp
      rw [hsum]
      change (∫ z, f (Prod.fst z) ∂p.measure) + (∫ z, g (Prod.snd z) ∂p.measure) = _
      rw [← integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
        ← integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,hx,hy]

private theorem majorant_neg_eq_minorant_image (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) :
    realMarginalMinorantCosts μ ν c = (fun v : ℝ => -v) ''
      realMarginalMajorantCosts μ ν (fun z => -c z) := by
  ext v
  constructor
  · rintro ⟨f,g,hf,hg,hfI,hgI,hcov,rfl⟩
    refine ⟨_,⟨-f,-g,hf.neg,hg.neg,hfI.neg,hgI.neg,?_,rfl⟩,?_⟩
    · intro x y
      exact (neg_le_neg (hcov x y)).trans_eq (neg_add _ _)
    · simp only [Pi.neg_apply,integral_neg,← neg_add,neg_neg]
  · rintro ⟨_,⟨f,g,hf,hg,hfI,hgI,hcov,rfl⟩,rfl⟩
    refine ⟨-f,-g,hf.neg,hg.neg,hfI.neg,hgI.neg,?_,?_⟩
    · intro x y
      have H := neg_le_neg (hcov x y)
      simpa only [Pi.neg_apply,neg_add,neg_neg] using H
    · simp only [Pi.neg_apply,integral_neg,neg_add]

variable [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y]

noncomputable local instance {N : ℕ} : MetricSpace (Fin N) :=
  TopologicalSpace.metrizableSpaceMetric _

private theorem compact_bounded_borel_near_majorant
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M)
    (v : ℝ) (hv : ∀ p : CompactQuotaLaw μ ν, (∫ z, c z ∂p.measure) ≤ v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ realMarginalMajorantCosts μ ν c, r ≤ v + ε := by
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  let n : ℕ := k+1
  let t : ℝ := n
  have htp : 0 < t := by positivity
  have hsmall : t⁻¹ < ε := by simpa only [t,n,Nat.cast_add,Nat.cast_one,one_div] using hk
  let N : ℕ := ⌈2 * t * M⌉₊
  let E : Set ((X × Y) × Fin N) := {z | (((z.2.val+1 : ℕ) : ℝ)) ≤ t * (c z.1 + M)}
  have hE : MeasurableSet E := measurableSet_le
    ((measurable_of_countable (fun j : Fin N => (((j.val+1 : ℕ) : ℝ)))).comp measurable_snd)
    (measurable_const.mul ((hc.comp measurable_fst).add measurable_const))
  have hscore (z : X × Y) :
      priceLayerScore E z.1 z.2 ≤ t * (c z+M) ∧ t*(c z+M) ≤ priceLayerScore E z.1 z.2 + 1 := by
    let a := t * (c z + M)
    let m : ℕ := ⌊a⌋₊
    have ha : 0 ≤ a := mul_nonneg htp.le (by linarith [(abs_le.mp (hb z)).1])
    have hm : m ≤ N := Nat.cast_le.mp ((Nat.floor_le ha).trans
      ((mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hb z)).2] : c z + M ≤ 2*M) htp.le).trans
        (by simpa only [N,mul_comm (2:ℝ) t,mul_assoc] using Nat.le_ceil (2*t*M))))
    have hs (j : Fin N) : (z.1,z.2) ∈ priceLayer E j ↔ j.val < m := by
      change ((j.val+1 : ℕ) : ℝ) ≤ a ↔ j.val < ⌊a⌋₊
      rw [← Nat.le_floor_iff ha,Nat.succ_le_iff]
    have he : priceLayerScore E z.1 z.2 = (m : ℝ) := by
      simp only [priceLayerScore,hs]
      rw [Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hm]
    rw [he]
    exact ⟨Nat.floor_le ha,(Nat.lt_floor_add_one a).le⟩
  have hmE (j : Fin N) : MeasurableSet (priceLayer E j) := measurable_id.prodMk measurable_const hE
  obtain ⟨hpr,hdu⟩ := bounded_borel_finite_level_marginal_dual μ ν E hE
  let V := marginalCoverCapacity (μ : Measure X) (ν : Measure Y) E
  have hV : V ≤ t*(v+M) := by
    apply hpr.2
    rintro _ ⟨p,rfl⟩
    let q : Fin N → X × Y → ℝ := fun j => (priceLayer E j).indicator (fun _ => 1)
    have hq (j : Fin N) : Integrable (q j) p.measure := (integrable_const 1).indicator (hmE j)
    have hcI : Integrable c p.measure :=
      Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun z =>
        by simpa only [Real.norm_eq_abs] using hb z)
    have hX := integral_mono (integrable_finsetSum _ (fun j _ => hq j))
      ((hcI.add (integrable_const M)).const_mul t) (fun z => (hscore z).1)
    have heq : (∫ z, ∑ j, q j z ∂p.measure) = ∑ j, p.measure.real (priceLayer E j) := by
      rw [integral_finsetSum _ (fun j _ => hq j)]
      exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hmE j)
    rw [heq,integral_const_mul] at hX
    simp only [Pi.add_apply] at hX
    rw [integral_add hcI (integrable_const M),integral_const,probReal_univ,one_smul] at hX
    have h := hv p
    have h' : (∫ z, c z ∂p.measure) + M ≤ v + M := by linarith
    exact hX.trans (mul_le_mul_of_nonneg_left h' htp.le)
  obtain ⟨f,g,hf,hg,hfb,hgb,hfg,hcst⟩ := hdu.1
  have hfi : Integrable f (μ : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable (Fintype.card (Fin N))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hfb x).1]; exact (hfb x).2)
  have hgi : Integrable g (ν : Measure Y) :=
    Integrable.of_bound hg.aestronglyMeasurable (Fintype.card (Fin N))
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hgb y).1]; exact (hgb y).2)
  let F (x : X) := t⁻¹ * f x + (t⁻¹-M)
  let G (y : Y) := t⁻¹ * g y
  have hcov (x : X) (y : Y) : c (x,y) ≤ F x + G y := by
    have h1 : priceLayerScore E x y + 1 ≤ f x + g y + 1 := by linarith [hfg x y]
    have H := mul_le_mul_of_nonneg_left ((hscore (x,y)).2.trans h1) (inv_nonneg.mpr htp.le)
    rw [inv_mul_cancel_left₀ htp.ne',mul_add,mul_add,mul_one] at H
    dsimp only [F,G]
    linarith
  refine ⟨_,⟨F,G,(measurable_const.mul hf).add measurable_const,measurable_const.mul hg,
    (hfi.const_mul _).add (integrable_const _),hgi.const_mul _,hcov,rfl⟩,?_⟩
  dsimp only [F,G]
  rw [integral_add (hfi.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have H := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr htp.le)
  rw [inv_mul_cancel_left₀ htp.ne'] at H
  change (∫ x, f x ∂(μ : Measure X)) + (∫ y, g y ∂(ν : Measure Y)) = V at hcst
  rw [← hcst,mul_add] at H
  linarith

/-- Exact bounded-Borel upper marginal dual on compact probability couplings,
for all real bounded Borel costs, not just finite-labelled scores. -/
theorem compact_bounded_borel_marginal_majorant_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsLUB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsGLB (realMarginalMajorantCosts μ ν c) v := by
  let S : Set ℝ := range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure
  have hS : S.Nonempty := range_nonempty _
  have hB : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨p,rfl⟩
    have H : |∫ z, c z ∂p.measure| ≤ M := by
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := p.measure) (f := c)
          (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z))
    exact (abs_le.mp H).2
  have hV := isLUB_csSup hS hB
  refine ⟨sSup S,hV,?_,?_⟩
  · intro r hr
    apply hV.2
    rintro _ ⟨p,rfl⟩
    exact realMarginalMajorant_weak p
      (Integrable.of_bound hc.aestronglyMeasurable M
        (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)) hr
  · intro r hr
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q,hq,hqr⟩ := compact_bounded_borel_near_majorant μ ν c hc M hb _
      (fun p => hV.1 (mem_range_self p)) ε hε
    exact (hr hq).trans hqr

/-- Exact bounded-Borel marginal minorant dual for the unconstrained
minimization over the actual prescribed compact probability couplings. -/
theorem compact_bounded_borel_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsGLB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsLUB (realMarginalMinorantCosts μ ν c) v := by
  obtain ⟨v,hv,hd⟩ := compact_bounded_borel_marginal_majorant_dual μ ν (fun z => -c z)
    hc.neg M (fun z => by simpa only [abs_neg] using hb z)
  refine ⟨-v,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    have H := hv.1 (mem_range_self p)
    rw [integral_neg] at H
    linarith
  · intro b hb'
    have H : v ≤ -b := hv.2 (by
      rintro _ ⟨p,rfl⟩
      change (∫ z, -c z ∂p.measure) ≤ -b
      rw [integral_neg]
      exact neg_le_neg (hb' (mem_range_self p)))
    linarith
  · rw [majorant_neg_eq_minorant_image]
    rintro _ ⟨r,hr,rfl⟩
    exact neg_le_neg (hd.1 hr)
  · intro b hb'
    have H : -b ≤ v := hd.2 (fun r hr => by
      have hh := hb' ((majorant_neg_eq_minorant_image μ ν c).symm ▸ mem_image_of_mem (fun z : ℝ => -z) hr)
      linarith)
    linarith

end RealMarginal

section StandardBorelMarginals

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]

private theorem real_cost_range_eq_of_equivalences
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (e : A ≃ᵐ X) (f : B ≃ᵐ Y) (c : A × B → ℝ) (hc : Measurable c) :
    (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) =
      (range fun p : CompactQuotaLaw (μ.map e) (ν.map f) =>
        ∫ z, (c ∘ Prod.map e.symm f.symm) z ∂p.measure) := by
  let h : Option Empty → A × B → ℝ := fun _ => c
  have he (Q : Empty → Prop) : (∀ i, Q i) ↔ True := ⟨fun _ => trivial,fun _ i => Empty.elim i⟩
  have H := feasible_physical_moment_values_eq_of_measurable_retractions μ ν h (fun _ => hc)
    Empty.elim e.measurable f.measurable e.symm.measurable f.symm.measurable e.left_inv f.left_inv
  simpa only [h,feasiblePhysicalMomentValues,Set.range,he,true_and] using H

private theorem realMinorantCosts_eq_of_equivalences
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (e : A ≃ᵐ X) (f : B ≃ᵐ Y) (c : A × B → ℝ) :
    realMarginalMinorantCosts μ ν c =
      realMarginalMinorantCosts (μ.map e) (ν.map f) (c ∘ Prod.map e.symm f.symm) := by
  ext v
  constructor
  · rintro ⟨u,w,hu,hw,huI,hwI,hcov,rfl⟩
    have hU : Integrable (u ∘ e.symm) (μ.map e : Measure X) := by
      change Integrable (u ∘ e.symm) ((μ : Measure A).map e)
      apply (integrable_map_equiv e (u ∘ e.symm)).mpr
      have H : (u ∘ e.symm) ∘ e = u := funext fun x => by simp
      rwa [H]
    have hW : Integrable (w ∘ f.symm) (ν.map f : Measure Y) := by
      change Integrable (w ∘ f.symm) ((ν : Measure B).map f)
      apply (integrable_map_equiv f (w ∘ f.symm)).mpr
      have H : (w ∘ f.symm) ∘ f = w := funext fun y => by simp
      rwa [H]
    refine ⟨u ∘ e.symm,w ∘ f.symm,hu.comp e.symm.measurable,hw.comp f.symm.measurable,hU,hW,
      (fun x y => hcov (e.symm x) (f.symm y)),?_⟩
    change (∫ x, (u ∘ e.symm) x ∂(μ : Measure A).map e) +
      (∫ y, (w ∘ f.symm) y ∂(ν : Measure B).map f) = _
    rw [integral_map_equiv e,integral_map_equiv f]
    simp only [Function.comp_apply,e.symm_apply_apply,f.symm_apply_apply]
  · rintro ⟨u,w,hu,hw,huI,hwI,hcov,rfl⟩
    have hU : Integrable (u ∘ e) (μ : Measure A) := (integrable_map_equiv e u).mp huI
    have hW : Integrable (w ∘ f) (ν : Measure B) := (integrable_map_equiv f w).mp hwI
    refine ⟨u ∘ e,w ∘ f,hu.comp e.measurable,hw.comp f.measurable,hU,hW,?_,?_⟩
    · intro x y
      have H := hcov (e x) (f y)
      change u (e x) + w (f y) ≤ c (e.symm (e x),f.symm (f y)) at H
      simpa only [Function.comp_apply,e.symm_apply_apply,f.symm_apply_apply] using H
    · exact congrArg₂ (·+·) (integral_map_equiv e u).symm (integral_map_equiv f w).symm

variable [StandardBorelSpace A] [StandardBorelSpace B]

noncomputable local instance : MetricSpace (ℕ → Bool) :=
  TopologicalSpace.metrizableSpaceMetric _

/-- Bounded-Borel two-marginal minimization duality on arbitrary standard
Borel spaces, with all physical point pairs in the minorant constraint. -/
theorem bounded_borel_marginal_dual
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) (c : A × B → ℝ)
    (hc : Measurable c) (M : ℝ) (hb : ∀ z, |c z| ≤ M) :
    ∃ v : ℝ, IsGLB (range fun p : CompactQuotaLaw μ ν => ∫ z, c z ∂p.measure) v ∧
      IsLUB (realMarginalMinorantCosts μ ν c) v := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_closed_cantor_measurable_presentation A
  obtain ⟨L,hL,⟨f⟩⟩ := exists_closed_cantor_measurable_presentation B
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL.isCompact
  rw [real_cost_range_eq_of_equivalences μ ν e f c hc,realMinorantCosts_eq_of_equivalences μ ν e f c]
  exact compact_bounded_borel_marginal_dual (μ.map e) (ν.map f) (c ∘ Prod.map e.symm f.symm)
    (hc.comp (e.symm.measurable.prodMap f.symm.measurable)) M (fun z => hb (Prod.map e.symm f.symm z))

end StandardBorelMarginals

section ScheduledCost

variable {Z J : Type*} [MeasurableSpace Z]

private theorem measured_momentPrice (m : J →₀ ℝ) (u : J → Z → ℝ)
    (hu : ∀ i, Measurable (u i)) : Measurable (fun z => momentPrice m (fun i => u i z)) := by
  simp only [momentPrice,Finsupp.sum]
  exact m.support.measurable_sum fun j _ => measurable_const.mul (hu j)

private theorem abs_momentPrice_le (m : J →₀ ℝ) (u b : J → ℝ) (hb : ∀ i, |u i| ≤ b i) :
    |momentPrice m u| ≤ ∑ i ∈ m.support, |m i| * b i := by
  unfold momentPrice Finsupp.sum
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))

private theorem integrable_momentPrice {p : Measure Z} (m : J →₀ ℝ) (u : J → Z → ℝ)
    (hu : ∀ i, Integrable (u i) p) : Integrable (fun z => momentPrice m (fun i => u i z)) p := by
  simp only [momentPrice,Finsupp.sum]
  exact integrable_finsetSum _ (fun j _ => (hu j).const_mul _)

private theorem integral_momentPrice {p : Measure Z} (m : J →₀ ℝ) (u : J → Z → ℝ)
    (hu : ∀ i, Integrable (u i) p) :
    (∫ z, momentPrice m (fun i => u i z) ∂p) = momentPrice m (fun i => ∫ z, u i z ∂p) := by
  simp only [momentPrice,Finsupp.sum]
  rw [integral_finsetSum _ (fun j _ => (hu j).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul (m i) (u i)

private theorem momentPrice_sub (m : J →₀ ℝ) (u v : J → ℝ) :
    momentPrice m (fun i => u i - v i) = momentPrice m u - momentPrice m v := by
  simp only [momentPrice,Finsupp.sum,mul_sub,Finset.sum_sub_distrib]

variable {I : Type*}

/-- The actual bounded Borel inner cost for one finite signed moment price
and one finite schedule price. -/
@[expose] noncomputable def physicalPricedMomentIntegrand (u : Option I → Z → ℝ) (c : I → ℝ)
    (D : Option I → ℕ → Set Z) (α : ℕ → ℝ) (m : I →₀ ℝ) (θ : (Option I × ℕ) →₀ ℝ)
    (z : Z) : ℝ :=
  u none z + momentPrice m (fun i => u (some i) z - c i) +
    momentPrice θ (fun j => α j.2 - (D j.1 j.2).indicator (fun _ => 1) z)

private theorem physicalPricedMomentIntegrand_bounded_borel (u : Option I → Z → ℝ)
    (hu : ∀ i, Measurable (u i)) (M : Option I → ℝ) (hb : ∀ i z, |u i z| ≤ M i)
    (c : I → ℝ) (D : Option I → ℕ → Set Z) (hD : ∀ i n, MeasurableSet (D i n)) (α : ℕ → ℝ)
    (m : I →₀ ℝ) (θ : (Option I × ℕ) →₀ ℝ) :
    Measurable (physicalPricedMomentIntegrand u c D α m θ) ∧
      ∃ L : ℝ, ∀ z, |physicalPricedMomentIntegrand u c D α m θ z| ≤ L := by
  let a (i : I) (z : Z) := u (some i) z - c i
  let b (j : Option I × ℕ) (z : Z) := α j.2 - (D j.1 j.2).indicator (fun _ => 1) z
  have ha (i : I) : Measurable (a i) := (hu _).sub measurable_const
  have hd (j : Option I × ℕ) : Measurable (b j) :=
    measurable_const.sub (measurable_const.indicator (hD j.1 j.2))
  let A (i : I) := M (some i) + |c i|
  let B (j : Option I × ℕ) := |α j.2| + 1
  have hA (i : I) (z : Z) : |a i z| ≤ A i :=
    (abs_sub _ _).trans (add_le_add (hb (some i) z) le_rfl)
  have hB (j : Option I × ℕ) (z : Z) : |b j z| ≤ B j := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    by_cases h : z ∈ D j.1 j.2 <;> simp [h]
  refine ⟨((hu none).add (measured_momentPrice m a ha)).add (measured_momentPrice θ b hd),?_⟩
  refine ⟨M none + (∑ i ∈ m.support, |m i| * A i) + ∑ j ∈ θ.support, |θ j| * B j,fun z => ?_⟩
  change |u none z + momentPrice m (fun i => a i z) + momentPrice θ (fun j => b j z)| ≤ _
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hb none z) (abs_momentPrice_le m _ A (fun i => hA i z))))
    (abs_momentPrice_le θ _ B (fun j => hB j z)))

/-- The ordinary Borel transport integrand evaluates exactly to the literal
joint moment/schedule price expression, under every physical coupling. -/
theorem integral_physicalPricedMomentIntegrand (p : ProbabilityMeasure Z)
    (u : Option I → Z → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hb : ∀ i z, |u i z| ≤ M i)
    (c : I → ℝ) (D : Option I → ℕ → Set Z) (hD : ∀ i n, MeasurableSet (D i n)) (α : ℕ → ℝ)
    (m : I →₀ ℝ) (θ : (Option I × ℕ) →₀ ℝ) :
    (∫ z, physicalPricedMomentIntegrand u c D α m θ z ∂(p : Measure Z)) =
      (∫ z, u none z ∂(p : Measure Z)) + momentPrice m (fun i => ∫ z, u (some i) z ∂(p : Measure Z)) -
        momentPrice m c + momentPrice θ (fun j => physicalScheduleDeficit D α j p) := by
  let ρ : Measure Z := p
  have huI (i : Option I) : Integrable (u i) ρ :=
    Integrable.of_bound (hu i).aestronglyMeasurable (M i)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb i z)
  let a (i : I) (z : Z) := u (some i) z - c i
  let b (j : Option I × ℕ) (z : Z) := α j.2 - (D j.1 j.2).indicator (fun _ => 1) z
  have ha (i : I) : Integrable (a i) ρ := (huI _).sub (integrable_const _)
  have hd (j : Option I × ℕ) : Integrable (b j) ρ :=
    (integrable_const _).sub ((integrable_const _).indicator (hD j.1 j.2))
  have hA (i : I) : (∫ z, a i z ∂ρ) = (∫ z, u (some i) z ∂ρ) - c i := by
    change (∫ z, u (some i) z - c i ∂ρ) = _
    rw [integral_sub (huI _) (integrable_const _),integral_const]
    simp only [ρ,probReal_univ,one_smul]
  have hB (j : Option I × ℕ) :
      (∫ z, b j z ∂ρ) = physicalScheduleDeficit D α j p := by
    change (∫ z, α j.2 - (D j.1 j.2).indicator (fun _ => 1) z ∂ρ) = _
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hD j.1 j.2)),
      integral_const,integral_indicator_const (1 : ℝ) (hD j.1 j.2)]
    simp only [ρ,probReal_univ,physicalScheduleDeficit,smul_eq_mul,one_mul,mul_one]
  let F (z : Z) := momentPrice m (fun i => a i z)
  let G (z : Z) := momentPrice θ (fun j => b j z)
  have hF : Integrable F ρ := integrable_momentPrice m a ha
  have hG : Integrable G ρ := integrable_momentPrice θ b hd
  change (∫ z, u none z + F z + G z ∂ρ) = _
  have hsum : (∫ z, u none z + F z + G z ∂ρ) =
      ((∫ z, u none z ∂ρ) + ∫ z, F z ∂ρ) + ∫ z, G z ∂ρ := by
    have H := integral_add ((huI none).add hF) hG
    have H' := congrArg (fun x : ℝ => x + ∫ z, G z ∂ρ) (integral_add (huI none) hF)
    exact (by simpa only [Pi.add_apply] using H.trans H')
  rw [hsum]
  dsimp only [F,G]
  rw [integral_momentPrice m a ha,integral_momentPrice θ b hd]
  simp only [hA,hB,momentPrice_sub]
  ring

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Edition VII 13.4.1 lines 71–73: every inner joint priced infimum has
the ordinary pointwise measurable marginal dual. No interchange with the
moment or schedule price optimizations is asserted. -/
theorem schedule_priced_inf_has_bounded_borel_marginal_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hb : ∀ i z, |u i z| ≤ M i)
    (c : I → ℝ) (D : Option I → ℕ → Set (X × Y)) (hD : ∀ i n, MeasurableSet (D i n))
    (α : ℕ → ℝ) (m : I →₀ ℝ) (θ : (Option I × ℕ) →₀ ℝ) :
    IsLUB (realMarginalMinorantCosts μ ν (physicalPricedMomentIntegrand u c D α m θ))
      (schedulePricedInf (compactScheduleMomentCost (μ := μ) (ν := ν) u c m)
        (fun j p => physicalScheduleDeficit D α j p.val) θ) := by
  let f := physicalPricedMomentIntegrand u c D α m θ
  obtain ⟨hf,L,hL⟩ := physicalPricedMomentIntegrand_bounded_borel u hu M hb c D hD α m θ
  obtain ⟨v,hv,hd⟩ := compact_bounded_borel_marginal_dual μ ν f hf L hL
  have he (p : CompactQuotaLaw μ ν) :
      (∫ z, f z ∂p.measure) = compactScheduleMomentCost u c m p +
        momentPrice θ (fun j => physicalScheduleDeficit D α j p.val) :=
    integral_physicalPricedMomentIntegrand p.val u hu M hb c D hD α m θ
  have heq : (fun p : CompactQuotaLaw μ ν => ∫ z, f z ∂p.measure) =
      (fun p => compactScheduleMomentCost u c m p +
        momentPrice θ (fun j => physicalScheduleDeficit D α j p.val)) := funext he
  rw [heq] at hv
  rw [schedulePricedInf,hv.csInf_eq (range_nonempty _)]
  exact hd

end ScheduledCost

end InvariantsUniversality.Transport.Capacity

