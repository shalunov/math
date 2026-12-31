module

public import Solution
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 600000

/-- A representative of conditional availability, together with its physical
partial row. The upper bound is on each full pushforward, not only its mass. -/
structure ConditionalAvailability (P : Y → Measure S) (p : S → X)
    (μ : Measure X) (C : Set S) (A : Set X) : Prop where
  measurable : MeasurableSet A
  upper : ∀ y, ((P y).restrict C).map p ≤ μ.restrict A
  realize : ∃ ρ, PartialAvailableRow P p μ A ρ ∧ ρ Cᶜ = 0

private theorem restrict_eq_self_for_null_compl {α : Measure S} {C : Set S}
    (h : α Cᶜ = 0) : α.restrict C = α :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h)

private theorem restrict_le_of_le_of_null_compl {α β : Measure S} {C : Set S}
    (hle : α ≤ β) (hn : α Cᶜ = 0) : α ≤ β.restrict C :=
  (restrict_eq_self_for_null_compl hn).symm.trans_le (Measure.restrict_mono_measure hle _)

theorem conditionalAvailability_exists (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) {C : Set S} (hC : MeasurableSet C) :
    ∃ A, ConditionalAvailability P p μ C A := by
  classical
  let V (y : Y) := partialRowPatch ((P y).restrict C) p μ
  obtain ⟨J,hJ,hcover⟩ := finiteMeasure_countable_essential_cover μ V
    (fun _ => partialRowPatch_measurable _ _ _)
  let : Countable J := hJ.to_subtype
  let A := ⋃ y : J, V y.1
  have hA : MeasurableSet A := MeasurableSet.iUnion (fun _ => partialRowPatch_measurable _ _ _)
  refine ⟨A,⟨hA,?_,?_⟩⟩
  · intro y
    have hle : ((P y).restrict C).map p ≤ μ :=
      (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP y)
    apply restrict_le_of_le_of_null_compl hle
    rw [Measure.map_apply hp hA.compl]
    apply marginal_event_supported_on_patch hp μ hle hA.compl
    simpa only [sdiff_eq, inter_comm] using hcover y
  · obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
    let V' (j : Option J) : Set X := match j with
      | none => ∅
      | some i => V i.1
    let E (n : ℕ) := V' (f n)
    let D (n : ℕ) := disjointed E n
    have hE (n : ℕ) : MeasurableSet (E n) := by
      change MeasurableSet (V' (f n))
      cases f n with
      | none => exact MeasurableSet.empty
      | some i => exact partialRowPatch_measurable _ _ _
    have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hE n
    have hDA : (⋃ n, D n) = A := by
      change (⋃ n, disjointed E n) = _
      rw [iUnion_disjointed]
      change (⋃ n, V' (f n)) = _
      rw [hf.iUnion_comp V']
      ext x
      constructor
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        cases i with
        | none => exact False.elim hi
        | some j => exact mem_iUnion.mpr ⟨j,hi⟩
      · intro h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨some j,hj⟩
    have hlocal (n : ℕ) : ∃ ρ, PartialAvailableRow P p μ (D n) ρ ∧ ρ Cᶜ = 0 := by
      have hle : D n ⊆ E n := disjointed_le E n
      cases hn : f n with
      | none =>
        have hz : D n = ∅ := subset_empty_iff.mp (by simpa only [E, hn, V'] using hle)
        rw [hz]
        refine ⟨0,⟨CountablyGeneratedAC.zero P, by rw [Measure.map_zero, Measure.restrict_empty]⟩,?_⟩
        simp only [Measure.coe_zero,Pi.zero_apply]
      | some j =>
        obtain ⟨ρ,hrow,hac⟩ := normalized_cell_row_on_subset P hp μ hP j.1 (hD n)
          (by simpa only [E, hn, V', V] using hle : D n ⊆ partialRowPatch ((P j.1).restrict C) p μ)
        exact ⟨ρ,hrow,hac (by rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty])⟩
    choose ρ hρ hz using hlocal
    have hmap : (Measure.sum ρ).map p = μ.restrict A := by
      rw [← hDA, Measure.map_sum hp.aemeasurable,
        Measure.restrict_iUnion (disjoint_disjointed E) hD]
      exact congrArg Measure.sum (funext fun n => (hρ n).2)
    exact ⟨Measure.sum ρ,⟨CountablyGeneratedAC.sum (fun n => (hρ n).1),hmap⟩,
      by rw [Measure.sum_apply _ hC.compl]; exact ENNReal.tsum_eq_zero.mpr hz⟩

/-- All availability can be concentrated simultaneously on one full lift. -/
theorem ConditionalAvailability.attains (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    [Nonempty Y] {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {C : Set S} (_hC : MeasurableSet C) {A : Set X} (hA : ConditionalAvailability P p μ C A) :
    ∃ y, ((P y).restrict C).map p = μ.restrict A := by
  obtain ⟨ρ,hρ,hz⟩ := hA.realize
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let v := (P y₀).restrict (p ⁻¹' Aᶜ)
  have hv : v.map p = μ.restrict Aᶜ := by
    change ((P y₀).restrict (p ⁻¹' Aᶜ)).map p = _
    rw [← Measure.restrict_map hp hA.measurable.compl,hP]
  have hsum : (ρ + v).map p = μ := by
    rw [Measure.map_add _ _ hp,hρ.2,hv,Measure.restrict_add_restrict_compl hA.measurable]
  let : IsFiniteMeasure (ρ+v) := measure_solidHull_finite hp hsum.le
  obtain ⟨y,hy⟩ := hFull (ρ+v)
    (hρ.1.add ((CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self)) hsum
  refine ⟨y,le_antisymm (hA.upper y) ?_⟩
  rw [← hρ.2]
  apply Measure.map_mono _ hp
  rw [hy]
  calc
    ρ = ρ.restrict C := (restrict_eq_self_for_null_compl hz).symm
    _ ≤ (ρ + v).restrict C := Measure.restrict_mono_measure
      (le_add_of_nonneg_right (bot_le : (0 : Measure S) ≤ v)) C

/-- Exact countable concentration in measure-valued coordinates. Each
coordinate is the base measure with the specified RN density. -/
theorem conditionalAvailability_partition (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {I : Type*} [Countable I] (C : I → Set S) (A : I → Set X)
    (hC : ∀ i, MeasurableSet (C i)) (hD : Pairwise (Function.onFun Disjoint C))
    (hU : ⋃ i, C i = univ) (hA : ∀ i, ConditionalAvailability P p μ (C i) (A i))
    (γ : I → Measure X) :
    (∃ y, ∀ i, ((P y).restrict (C i)).map p = γ i) ↔
      Measure.sum γ = μ ∧ ∀ i, γ i ≤ μ.restrict (A i) := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨?_, fun i => (hy i).symm.trans_le ((hA i).upper y)⟩
    rw [← hP y, ← Measure.restrict_univ (μ := P y), ← hU,
      Measure.restrict_iUnion hD hC, Measure.map_sum hp.aemeasurable]
    exact congrArg Measure.sum (funext fun i => (hy i).symm)
  · rintro ⟨hγ,hsub⟩
    choose ρ hρ hz using fun i => (hA i).realize
    let v (i : I) := baseDensityRow p (μ.restrict (A i)) (ρ i) (γ i)
    have hvmap (i : I) : (v i).map p = γ i := by
      let : IsFiniteMeasure (γ i) := isFiniteMeasure_of_le _ (hsub i)
      exact baseDensityRow_map hp (hρ i).2 (hsub i).absolutelyContinuous
    have hvac (i : I) : v i ≪ ρ i := baseDensityRow_AC p _ _ _
    have hbase : (Measure.sum v).map p = μ := by
      rw [Measure.map_sum hp.aemeasurable, congrArg Measure.sum (funext hvmap), hγ]
    let : IsFiniteMeasure (Measure.sum v) := measure_solidHull_finite hp hbase.le
    obtain ⟨y,hy⟩ := hFull (Measure.sum v)
      (CountablyGeneratedAC.sum (fun i => (hρ i).1.trans_ac (hvac i))) hbase
    refine ⟨y,fun i => ?_⟩
    have hrestrict : (Measure.sum v).restrict (C i) = v i := by
      rw [Measure.restrict_sum _ (hC i)]
      have heq : (v i).restrict (C i) = v i := restrict_eq_self_for_null_compl (hvac i (hz i))
      classical
      ext1 B hB
      rw [Measure.sum_apply _ hB, tsum_eq_single i]
      · rw [heq]
      · intro j hj
        have h0 : v j (C i) = 0 := hvac j (measure_mono_null
          (fun x hx hxj => (disjoint_left.mp (hD (Ne.symm hj))) hx hxj) (hz j))
        rw [Measure.restrict_zero_set h0,Measure.coe_zero,Pi.zero_apply]
    rw [hy,hrestrict,hvmap]


/-- A base cut restricts conditional availability with no topological or
point-fibre assumption. -/
theorem ConditionalAvailability.base_cut (P : Y → Measure S)
    {p : S → X} (hp : Measurable p) (μ : Measure X)
    {C : Set S} {A B : Set X} (hB : MeasurableSet B)
    (h : ConditionalAvailability P p μ C A) :
    ConditionalAvailability P p μ (C ∩ p ⁻¹' B) (A ∩ B) := by
  refine ⟨h.measurable.inter hB,?_,?_⟩
  · intro y
    rw [inter_comm C, ← Measure.restrict_restrict (hp hB), ← Measure.restrict_map hp hB]
    simpa only [Measure.restrict_restrict hB, inter_comm B A] using
      Measure.restrict_mono_measure (h.upper y) B
  · obtain ⟨ρ,hρ,h0⟩ := h.realize
    refine ⟨ρ.restrict (p ⁻¹' B),⟨hρ.1.mono Measure.restrict_le_self,?_⟩,?_⟩
    · rw [← Measure.restrict_map hp hB,hρ.2,Measure.restrict_restrict hB,inter_comm B A]
    · rw [Measure.restrict_apply' (hp hB)]
      apply measure_mono_null _ h0
      intro x hx hxC
      exact hx.1 ⟨hxC,hx.2⟩

private theorem measure_restrict_compl_self_null (μ : Measure X) {A : Set X}
    (hA : MeasurableSet A) : μ.restrict A Aᶜ = 0 := by
  rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]

private theorem restrict_le_entails_ae_le (μ : Measure X) {A B : Set X}
    (hB : MeasurableSet B) (h : μ.restrict A ≤ μ.restrict B) : μ (A \ B) = 0 := by
  have hv := (h Bᶜ).trans_eq (measure_restrict_compl_self_null μ hB)
  rw [Measure.restrict_apply hB.compl,inter_comm] at hv
  exact nonpos_iff_eq_zero.mp hv

/-- The essential union rule, on the actual measurable events; no single
conull set for uncountably many tests is used. -/
theorem ConditionalAvailability.iUnion (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {I : Type*} [Countable I] (C : I → Set S) (A : I → Set X)
    (hC : ∀ i, MeasurableSet (C i))
    (h : ∀ i, ConditionalAvailability P p μ (C i) (A i))
    {B : Set X} (hB : ConditionalAvailability P p μ (⋃ i, C i) B) :
    B =ᵐ[μ] ⋃ i, A i := by
  let U := ⋃ i, A i
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i => (h i).measurable)
  apply ae_eq_set.mpr
  constructor
  · obtain ⟨y,hy⟩ := hB.attains P hp μ hP hFull (MeasurableSet.iUnion hC)
    apply restrict_le_entails_ae_le μ hU
    rw [← hy]
    apply restrict_le_of_le_of_null_compl
      ((Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP y))
    rw [Measure.map_apply hp hU.compl,Measure.restrict_apply (hp hU.compl),inter_iUnion]
    apply measure_iUnion_null
    intro i
    have h₁ := ((h i).upper y) Uᶜ
    rw [Measure.map_apply hp hU.compl,Measure.restrict_apply (hp hU.compl)] at h₁
    apply nonpos_iff_eq_zero.mp (h₁.trans_eq ?_)
    rw [Measure.restrict_apply hU.compl]
    have hzero : Uᶜ ∩ A i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1 (mem_iUnion.mpr ⟨i,hx.2⟩)
    rw [hzero,measure_empty]
  · change μ (U \ B) = 0
    change μ ((⋃ i, A i) \ B) = 0
    rw [iUnion_sdiff]
    apply measure_iUnion_null
    intro i
    obtain ⟨y,hy⟩ := (h i).attains P hp μ hP hFull (hC i)
    apply restrict_le_entails_ae_le μ hB.measurable
    rw [← hy]
    exact (Measure.map_mono (Measure.restrict_mono_set _ (subset_iUnion C i)) hp).trans
      (hB.upper y)

/-- The event maxima and minima of Concentration, attained in the given
full lift family. -/
theorem conditionalAvailability_extrema (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {C : Set S} (hC : MeasurableSet C) {A B : Set X}
    (hA : ConditionalAvailability P p μ C A)
    (hB : ConditionalAvailability P p μ Cᶜ B) :
    (∀ y, μ univ - μ B ≤ P y C ∧ P y C ≤ μ A) ∧
      (∃ y, P y C = μ A) ∧ (∃ y, P y C = μ univ - μ B) := by
  have huniv (y : Y) : P y univ = μ univ := by
    rw [← hP y,Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  have hvalue (y : Y) (D : Set S) : ((P y).restrict D).map p univ = P y D := by
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  refine ⟨fun y => ⟨?_,?_⟩,?_,?_⟩
  · have h := (hB.upper y) univ
    rw [hvalue,Measure.restrict_apply_univ] at h
    have he := measure_compl (μ := P y) hC (measure_ne_top _ _)
    exact (tsub_le_tsub_left h _).trans_eq (by rw [← huniv y, he, ENNReal.sub_sub_cancel
      (measure_ne_top _ _) (measure_mono (subset_univ _))])
  · simpa only [hvalue,Measure.restrict_apply_univ] using (hA.upper y) univ
  · obtain ⟨y,hy⟩ := hA.attains P hp μ hP hFull hC
    exact ⟨y,by simpa only [hvalue,Measure.restrict_apply_univ] using (congrArg
      (fun q : Measure X => q univ) hy)⟩
  · obtain ⟨y,hy⟩ := hB.attains P hp μ hP hFull hC.compl
    have h : P y Cᶜ = μ B := by
      simpa only [hvalue,Measure.restrict_apply_univ] using congrArg (fun q : Measure X => q univ) hy
    refine ⟨y,?_⟩
    rw [← h, ← huniv y, measure_compl hC (measure_ne_top _ _),
      ENNReal.sub_sub_cancel (measure_ne_top _ _) (measure_mono (subset_univ _))]

/-- RN form of the countable partition criterion (all equalities are
relative to the indicated measure, not simultaneous pointwise versions). -/
theorem conditionalAvailability_partition_rn (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {I : Type*} [Countable I] (C : I → Set S) (A : I → Set X)
    (hC : ∀ i, MeasurableSet (C i)) (hD : Pairwise (Function.onFun Disjoint C))
    (hU : ⋃ i, C i = univ) (hA : ∀ i, ConditionalAvailability P p μ (C i) (A i))
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∃ y, ∀ i, (((P y).restrict (C i)).map p).rnDeriv μ =ᵐ[μ] f i) ↔
      (∑' i, f i) =ᵐ[μ] (1 : X → ℝ≥0∞) ∧ ∀ i, f i =ᵐ[μ.restrict (A i)ᶜ] 0 := by
  have he (y : Y) (i : I) : (((P y).restrict (C i)).map p).rnDeriv μ =ᵐ[μ] f i ↔
      ((P y).restrict (C i)).map p = μ.withDensity (f i) := by
    let γ := ((P y).restrict (C i)).map p
    have hle : γ ≤ μ := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP y)
    let : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hle
    have hr : μ.withDensity (γ.rnDeriv μ) = γ := Measure.withDensity_rnDeriv_eq _ _ hle.absolutelyContinuous
    have hrn := withDensity_eq_iff_of_sigmaFinite (μ := μ)
      (Measure.measurable_rnDeriv γ μ).aemeasurable (hf i).aemeasurable
    simpa only [hr] using hrn.symm
  simp only [he]
  rw [conditionalAvailability_partition P hp μ hP hFull C A hC hD hU hA,
    ← withDensity_tsum hf]
  have hs : Measurable (∑' i, f i) := by
    simp_rw [show (∑' i, f i) = fun x => ∑' i, f i x by
      funext x; exact Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
    set_option linter.deprecated false in
    exact Measurable.ennreal_tsum hf
  have h1 : Measurable (1 : X → ℝ≥0∞) := measurable_const
  have ht := withDensity_eq_iff_of_sigmaFinite (μ := μ) hs.aemeasurable h1.aemeasurable
  have hμ : μ.withDensity (∑' i, f i) = μ ↔
      (∑' i, f i) =ᵐ[μ] (1 : X → ℝ≥0∞) := by
    simpa only [withDensity_one] using ht
  rw [hμ]
  apply and_congr_right
  intro hsum
  have hu : Measure.sum (fun i => μ.withDensity (f i)) = μ := by
    rw [← withDensity_tsum hf,withDensity_congr_ae hsum,withDensity_one]
  have hle (i : I) : μ.withDensity (f i) ≤ μ := (Measure.le_sum _ i).trans_eq hu
  have hz (i : I) : μ.withDensity (f i) (A i)ᶜ = 0 ↔ f i =ᵐ[μ.restrict (A i)ᶜ] 0 := by
    rw [withDensity_apply _ (hA i).measurable.compl,lintegral_eq_zero_iff (hf i)]
  apply forall_congr'
  intro i
  rw [← hz]
  constructor
  · intro h
    exact nonpos_iff_eq_zero.mp ((h _).trans_eq (measure_restrict_compl_self_null μ (hA i).measurable))
  · exact restrict_le_of_le_of_null_compl (hle i)

#print axioms conditionalAvailability_exists
#print axioms ConditionalAvailability.attains
#print axioms conditionalAvailability_partition
#print axioms ConditionalAvailability.base_cut
#print axioms ConditionalAvailability.iUnion
#print axioms conditionalAvailability_extrema
#print axioms conditionalAvailability_partition_rn


/-- The representative is precisely the essential union of RN supports:
every lift vanishes off it, and one lift has the indicator as its density. -/
theorem ConditionalAvailability.rn_support
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {C : Set S} (hC : MeasurableSet C) {A : Set X}
    (h : ConditionalAvailability P p μ C A) :
    (∀ y, (((P y).restrict C).map p).rnDeriv μ =ᵐ[μ.restrict Aᶜ] 0) ∧
    ∃ y, (((P y).restrict C).map p).rnDeriv μ =ᵐ[μ] A.indicator 1 := by
  have hac (y : Y) : ((P y).restrict C).map p ≪ μ :=
    ((h.upper y).trans (Measure.restrict_le_self : μ.restrict A ≤ μ)).absolutelyContinuous
  have hwd (y : Y) : μ.withDensity ((((P y).restrict C).map p).rnDeriv μ) =
      ((P y).restrict C).map p :=
    Measure.withDensity_rnDeriv_eq _ _ (hac y)
  refine ⟨fun y => ?_,?_⟩
  · have hz : (((P y).restrict C).map p) Aᶜ = 0 :=
      nonpos_iff_eq_zero.mp (((h.upper y) _).trans_eq (measure_restrict_compl_self_null μ h.measurable))
    rw [← hwd y, withDensity_apply _ h.measurable.compl,
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at hz
    exact hz
  · obtain ⟨y,hy⟩ := h.attains P hp μ hP hFull hC
    have h1 : Measurable (1 : X → ℝ≥0∞) := measurable_const
    refine ⟨y,(withDensity_eq_iff_of_sigmaFinite (μ := μ) (Measure.measurable_rnDeriv _ _).aemeasurable
      (h1.indicator h.measurable).aemeasurable).mp ?_⟩
    rw [hwd y,hy,withDensity_indicator_one h.measurable]

#print axioms ConditionalAvailability.rn_support

universe u v

/-- The generated-completeness input is a consequence for the literal
family of all fixed-marginal members of any positive band. Only the
usual finite positive AC and sum closures of a band are needed. -/
theorem generatedComplete_fixedMarginal_positiveBand
    {S : Type u} {X : Type v} [MeasurableSpace S] [MeasurableSpace X]
    (H : Set (Measure S)) {p : S → X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ]
    (hAC : ∀ ρ ∈ H, IsFiniteMeasure ρ → ∀ σ : Measure S,
      IsFiniteMeasure σ → σ ≪ ρ → σ ∈ H)
    (hSum : ∀ (I : Type u) [Countable I] (q : I → Measure S),
      (∀ i, q i ∈ H) → IsFiniteMeasure (Measure.sum q) → Measure.sum q ∈ H) :
    GeneratedCompleteLiftFamily
      (fun y : {r : Measure S // r ∈ H ∧ r.map p = μ} => y.1) p μ := by
  let Y := {r : Measure S // r ∈ H ∧ r.map p = μ}
  let P (i : Y) := i.1
  intro ρ hfin hgen hmap
  obtain ⟨J,hJ,hρ⟩ := hgen
  let : Countable J := hJ.to_subtype
  have hP (i : J) : IsFiniteMeasure (P i.1) :=
    measure_solidHull_finite hp i.1.2.2.le
  obtain ⟨c,hc,hcfin⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable (ε := ∞)
    (by simp) (fun i : J => P i.1 univ) (fun i => by let : IsFiniteMeasure (P i.1) := hP i; exact measure_ne_top _ _)
  let q (i : J) : Measure S := (c i : ℝ≥0∞) • P i.1
  have hqfin : IsFiniteMeasure (Measure.sum q) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa only [q,Measure.smul_apply,smul_eq_mul,mul_comm] using hcfin
  have hqin (i : J) : q i ∈ H := by
    let : IsFiniteMeasure (Measure.sum q) := hqfin
    apply hAC _ i.1.2.1 (hP i) _ (isFiniteMeasure_of_le _ (Measure.le_sum q i))
    intro D hD
    have hD' : P i.1 D = 0 := hD
    simp only [q,Measure.smul_apply,smul_eq_mul,hD',mul_zero]
  have hρ' : ρ ≪ Measure.sum q := by
    apply hρ.trans
    intro D hD
    rw [Measure.sum_apply_of_countable] at hD ⊢
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    have hi := ENNReal.tsum_eq_zero.mp hD i
    change q i D = 0 at hi
    simp only [q,Measure.smul_apply,smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (ENNReal.coe_pos.mpr (hc i)).ne'
  exact ⟨⟨ρ,hAC _ (hSum J q hqin hqfin) hqfin _ hfin hρ',hmap⟩,rfl⟩

#print axioms generatedComplete_fixedMarginal_positiveBand

end InvariantsAndUniversality.MeasureGeometry
