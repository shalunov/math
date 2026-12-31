module

public import LRDonor.GeneratingObservations
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 600000

def SupportedBaseRow (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (B : Set X) (C : Set S) (ρ : Measure S) : Prop :=
  PartialAvailableRow P p μ B ρ ∧ ρ Cᶜ = 0

theorem SupportedBaseRow.finite {P : Y → Measure S} {p : S → X} (hp : Measurable p)
    {μ : Measure X} [IsFiniteMeasure μ] {B : Set X} {C : Set S} {ρ : Measure S}
    (h : SupportedBaseRow P p μ B C ρ) : IsFiniteMeasure ρ :=
  measure_solidHull_finite hp (h.1.2.le.trans Measure.restrict_le_self)

theorem SupportedBaseRow.localize {P : Y → Measure S} {p : S → X} (hp : Measurable p)
    {μ : Measure X} {B E : Set X} {C : Set S} {ρ : Measure S}
    (h : SupportedBaseRow P p μ B C ρ) (hE : MeasurableSet E) (hle : E ⊆ B) :
    SupportedBaseRow P p μ E C (ρ.restrict (p ⁻¹' E)) := by
  refine ⟨⟨h.1.1.mono Measure.restrict_le_self,?_⟩,Measure.restrict_le_self.absolutelyContinuous h.2⟩
  rw [← Measure.restrict_map hp hE,h.1.2,Measure.restrict_restrict hE,inter_eq_left.mpr hle]

theorem rankObservedOn_succ_of_append
    (P : Y → Measure S) (p : S → X) (μ : Measure X)
    {B E : Set X} (hEB : E ⊆ B) (hE : MeasurableSet E) (hpos : 0 < μ E)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (ρ : Fin n → Measure S) (hρ : ∀ i, SupportedBaseRow P p μ E (C i) (ρ i))
    {U : Set S} (hU : MeasurableSet U) (hs : ∀ i, Disjoint (C i) U)
    {v : Measure S} (hv : SupportedBaseRow P p μ E U v) :
    RankObservedOn P p μ {C | MeasurableSet C} B (n+1) := by
  let T : Fin (n+1) → Set S := Fin.lastCases U C
  let w : Fin (n+1) → Measure S := Fin.lastCases v ρ
  refine ⟨E,hEB,hE,hpos,T,?_,?_,?_⟩
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · simpa only [T,Function.onFun,Fin.lastCases_castSucc,Set.mem_ofPred_eq] using hC j
    · simpa only [T,Function.onFun,Fin.lastCases_last,Set.mem_ofPred_eq] using hU
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩ | rfl
      · simpa only [T,Function.onFun,Fin.lastCases_castSucc] using hd (fun h => hij (congrArg Fin.castSucc h))
      · simpa only [T,Function.onFun,Fin.lastCases_castSucc,Fin.lastCases_last] using hs i'
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩ | rfl
      · simpa only [T,Function.onFun,Fin.lastCases_castSucc,Fin.lastCases_last] using (hs j').symm
      · exact False.elim (hij rfl)
  · intro i
    refine ⟨w i,?_⟩
    change SupportedBaseRow P p μ E (T i) (w i)
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · simpa only [T,w,Fin.lastCases_castSucc] using hρ j
    · simpa only [T,w,Fin.lastCases_last] using hv

theorem rankObservedOn_succ_of_split
    (P : Y → Measure S) (p : S → X) (μ : Measure X)
    {B E : Set X} (hEB : E ⊆ B) (hE : MeasurableSet E) (hpos : 0 < μ E)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (ρ : Fin n → Measure S) (hρ : ∀ i, SupportedBaseRow P p μ E (C i) (ρ i))
    (i : Fin n) {U : Set S} (hU : MeasurableSet U)
    {u v : Measure S}
    (hu : SupportedBaseRow P p μ E (C i ∩ U) u)
    (hv : SupportedBaseRow P p μ E (C i ∩ Uᶜ) v) :
    RankObservedOn P p μ {C | MeasurableSet C} B (n+1) := by
  classical
  let W (j : Fin n) := if j = i then C i ∩ U else C j
  let σ (j : Fin n) := if j = i then u else ρ j
  have hW (j : Fin n) : W j ⊆ C j := by
    by_cases h : j = i
    · subst j
      simpa only [W,ite_eq_left rfl] using (inter_subset_left : C i ∩ U ⊆ C i)
    · simp only [W,ite_eq_right h,Subset.rfl]
  apply rankObservedOn_succ_of_append P p μ hEB hE hpos W _ _ σ _
    ((hC i).inter hU.compl) _ hv
  · intro j
    by_cases h : j = i
    · simp only [W,ite_eq_left h]
      exact (hC i).inter hU
    · simpa only [W,ite_eq_right h] using hC j
  · intro j k h
    exact (hd h).mono (hW j) (hW k)
  · intro j
    by_cases h : j = i
    · simpa only [W,σ,ite_eq_left h] using hu
    · simpa only [W,σ,ite_eq_right h] using hρ j
  · intro j
    by_cases h : j = i
    · apply disjoint_left.mpr
      intro x hx hy
      have hx' : x ∈ C i ∩ U := by simpa only [W,ite_eq_left h] using hx
      exact hy.2 hx'.2
    · exact (hd h).mono (hW j) inter_subset_left

/-- Full rows of the stopped physical cell, over exactly the
same restricted base, with no ambient spatial section imposed. -/
def StoppedCellLaw (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (B : Set X) (C : Set S) :=
  {ρ : Measure S // SupportedBaseRow P p μ B C ρ}

theorem stoppedCellLaw_forcedTrace
    (P : Y → Measure S) {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    {B : Set X} (hB : MeasurableSet B)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (ρ : Fin n → Measure S) (hρ : ∀ i, SupportedBaseRow P p μ B (C i) (ρ i))
    (hStop : ¬ RankObservedOn P p μ {C | MeasurableSet C} B (n+1))
    (i : Fin n) :
    UniformForcedTrace (fun y : StoppedCellLaw P p μ B (C i) => y.1) p univ := by
  let I := StoppedCellLaw P p μ B (C i)
  let Q (y : I) := y.1
  let : Nonempty I := ⟨⟨ρ i,hρ i⟩⟩
  let : ∀ y, IsFiniteMeasure (Q y) := fun y => y.2.finite hp
  have hQ (y : I) : (Q y).map p = μ.restrict B := y.2.1.2
  apply forcedTrace_of_no_cross Q hp (μ.restrict B) hQ MeasurableSet.univ
  intro t
  rcases t with ⟨⟨U,hU⟩,l,r⟩
  rw [univ_inter]
  let W := availabilityCross Q p (μ.restrict B) (⟨U,hU⟩,l,r)
  have hW : MeasurableSet W := availabilityCross_measurable _ _ _ _
  let E := B ∩ W
  have hE : MeasurableSet E := hB.inter hW
  by_contra hn
  have hpos : 0 < μ E := by
    change (μ.restrict B) W ≠ 0 at hn
    rw [Measure.restrict_apply hW,inter_comm] at hn
    exact bot_lt_iff_ne_bot.mpr hn
  obtain ⟨u,hu,hul⟩ := normalized_cell_row_on_subset Q hp (μ.restrict B) hQ l hE
    (fun _ hx => hx.2.1)
  obtain ⟨v,hv,hvr⟩ := normalized_cell_row_on_subset Q hp (μ.restrict B) hQ r hE
    (fun _ hx => hx.2.2)
  have huu : SupportedBaseRow P p μ E (C i ∩ U) u := by
    refine ⟨⟨hu.1.of_generators (fun y => y.2.1.1),?_⟩,?_⟩
    · rw [hu.2,Measure.restrict_restrict hE,inter_eq_left.mpr inter_subset_left]
    · rw [compl_inter]
      apply measure_union_null
      · exact (hul.trans Measure.restrict_le_self.absolutelyContinuous) l.2.2
      · apply hul
        rw [Measure.restrict_apply hU.compl,compl_inter_self,measure_empty]
  have hvv : SupportedBaseRow P p μ E (C i ∩ Uᶜ) v := by
    refine ⟨⟨hv.1.of_generators (fun y => y.2.1.1),?_⟩,?_⟩
    · rw [hv.2,Measure.restrict_restrict hE,inter_eq_left.mpr inter_subset_left]
    · rw [compl_inter,compl_compl]
      apply measure_union_null
      · exact (hvr.trans Measure.restrict_le_self.absolutelyContinuous) r.2.2
      · apply hvr
        rw [Measure.restrict_apply hU,inter_compl_self,measure_empty]
  exact hStop (rankObservedOn_succ_of_split P p μ inter_subset_left hE hpos C hC hd _
    (fun j => (hρ j).localize hp hE inter_subset_left) i hU huu hvv)

#print axioms stoppedCellLaw_forcedTrace


theorem stoppedCellLaw_unique
    (P : Y → Measure S) {p : S → X} (hp : Measurable p) (μ : Measure X)
    {B : Set X} {C : Set S}
    (h : UniformForcedTrace (fun y : StoppedCellLaw P p μ B C => y.1) p univ)
    (u v : StoppedCellLaw P p μ B C) : u.1 = v.1 := by
  let Q := fun y : StoppedCellLaw P p μ B C => y.1
  apply measure_eq_of_uniformForcedTrace hp MeasurableSet.univ h
    (CountablyGeneratedAC.generator Q u) (CountablyGeneratedAC.generator Q v)
  · rw [preimage_univ,Measure.restrict_univ]
  · rw [preimage_univ,Measure.restrict_univ]
  · exact u.2.1.2.trans v.2.1.2.symm

/-- On a stopped cell, every original lift's fragment is bounded by
the unique full cell law. The missing marginal is filled without
changing the actual carrier. -/
theorem stoppedCellLaw_dominates
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ)
    {B : Set X} (hB : MeasurableSet B) {C : Set S} (hC : MeasurableSet C)
    (h : UniformForcedTrace (fun y : StoppedCellLaw P p μ B C => y.1) p univ)
    (u : StoppedCellLaw P p μ B C) (y : Y) :
    (P y).restrict (C ∩ p ⁻¹' B) ≤ u.1 := by
  let v := (P y).restrict (C ∩ p ⁻¹' B)
  have hvm : v.map p ≤ μ.restrict B := calc
    v.map p ≤ ((P y).restrict (p ⁻¹' B)).map p :=
      Measure.map_mono (Measure.restrict_mono_set _ inter_subset_right) hp
    _ = μ.restrict B := by rw [← Measure.restrict_map hp hB,hP y]
  let γ := μ.restrict B - v.map p
  have hγ : γ ≤ μ.restrict B := fun E => Measure.sub_le E
  let : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγ
  let : IsFiniteMeasure (v.map p) := isFiniteMeasure_of_le _ hvm
  let w := baseDensityRow p (μ.restrict B) u.1 γ
  have hwac : w ≪ u.1 := baseDensityRow_AC p _ _ _
  have hwm : w.map p = γ := baseDensityRow_map hp u.2.1.2 hγ.absolutelyContinuous
  have hvmem : CountablyGeneratedAC P v :=
    (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  have hvz : v Cᶜ = 0 := by
    rw [show v = (P y).restrict (C ∩ p ⁻¹' B) from rfl,Measure.restrict_apply hC.compl]
    have he : Cᶜ ∩ (C ∩ p ⁻¹' B) = ∅ := by
      ext z
      simp only [mem_inter_iff,mem_compl_iff,notMem_empty,iff_false]
      exact fun h => h.1 h.2.1
    rw [he,measure_empty]
  let t : StoppedCellLaw P p μ B C := ⟨v+w,⟨⟨hvmem.add (u.2.1.1.trans_ac hwac),by
    rw [Measure.map_add _ _ hp,hwm,add_comm]
    exact Measure.sub_add_cancel_of_le hvm⟩,by
    rw [Measure.add_apply,hvz,hwac u.2.2,zero_add]⟩⟩
  have ht : v+w = u.1 := stoppedCellLaw_unique P hp μ h t u
  exact (Measure.le_add_right (le_rfl : v ≤ v)).trans_eq ht

/-- If the listed disjoint cells fail to cover a positive fragment,
that fragment produces one more live row. -/
theorem stoppedCells_cover_lifts
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) {B : Set X} (hB : MeasurableSet B)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (ρ : Fin n → Measure S) (hρ : ∀ i, SupportedBaseRow P p μ B (C i) (ρ i))
    (hStop : ¬ RankObservedOn P p μ {C | MeasurableSet C} B (n+1))
    (y : Y) : P y ((⋃ i, C i)ᶜ ∩ p ⁻¹' B) = 0 := by
  let F := (⋃ i, C i)ᶜ
  let U := F ∩ p ⁻¹' B
  have hF : MeasurableSet F := (MeasurableSet.iUnion hC).compl
  have hU : MeasurableSet U := hF.inter (hp hB)
  let w := (P y).restrict U
  let V := partialRowPatch w p μ
  have hV : MeasurableSet V := partialRowPatch_measurable _ _ _
  let E := B ∩ V
  have hE : MeasurableSet E := hB.inter hV
  by_contra hn
  have hpos : 0 < μ E := by
    by_contra hm
    have hle : w.map p ≤ μ := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP y)
    have hz := marginal_event_supported_on_patch hp μ hle hB (nonpos_iff_eq_zero.mp (le_of_not_gt hm))
    change (P y).restrict U (p ⁻¹' B) = 0 at hz
    rw [Measure.restrict_apply (hp hB),inter_eq_right.mpr inter_subset_right] at hz
    exact hn hz
  obtain ⟨v,hv,hvac⟩ := normalized_cell_row_on_subset P hp μ hP y hE
    (inter_subset_right : E ⊆ partialRowPatch ((P y).restrict U) p μ)
  have hv' : SupportedBaseRow P p μ E F v := by
    refine ⟨hv,hvac ?_⟩
    rw [Measure.restrict_apply hF.compl]
    have he : Fᶜ ∩ U = ∅ := by
      ext z
      simp only [U,mem_inter_iff,mem_compl_iff,notMem_empty,iff_false]
      exact fun h => h.1 h.2.1
    rw [he,measure_empty]
  have hs (i : Fin n) : Disjoint (C i) F :=
    disjoint_left.mpr fun z hz he => he (mem_iUnion.mpr ⟨i,hz⟩)
  exact hStop (rankObservedOn_succ_of_append P p μ inter_subset_left hE hpos C hC hd _
    (fun j => (hρ j).localize hp hE inter_subset_left) hF hs hv')

#print axioms stoppedCellLaw_dominates
#print axioms stoppedCells_cover_lifts


/-- Countable generation transfers a common null ideal of the generators
to every positive member of the band. -/
theorem generatedAC_absolutelyContinuous_of_generators
    {P : Y → Measure S} {ν α : Measure S} (hν : CountablyGeneratedAC P ν)
    (h : ∀ y, P y ≪ α) : ν ≪ α := by
  obtain ⟨J,hJ,hνJ⟩ := hν
  let : Countable J := hJ.to_subtype
  apply hνJ.trans
  intro D hD
  rw [Measure.sum_apply_of_countable]
  exact ENNReal.tsum_eq_zero.mpr (fun j => h j hD)

theorem stoppedCells_decompose (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) {B : Set X} (hB : MeasurableSet B)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C))
    (ρ : Fin n → Measure S) (hρ : ∀ i, SupportedBaseRow P p μ B (C i) (ρ i))
    (hStop : ¬ RankObservedOn P p μ {C | MeasurableSet C} B (n+1))
    (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
    (ν.restrict (p ⁻¹' B) = Measure.sum (fun i => ν.restrict (C i ∩ p ⁻¹' B))) ∧
    ∀ i, ν.restrict (C i ∩ p ⁻¹' B) ≪ ρ i ∧
      ν.restrict (C i ∩ p ⁻¹' B) =
        baseDensityRow p (μ.restrict B) (ρ i) ((ν.restrict (C i ∩ p ⁻¹' B)).map p) := by
  have htrace (i : Fin n) := stoppedCellLaw_forcedTrace P hp μ hB C hC hd ρ hρ hStop i
  refine ⟨?_,fun i => ?_⟩
  · have hac : CountablyGeneratedAC
        (fun y => (P y).restrict (p ⁻¹' B)) (ν.restrict (p ⁻¹' B)) :=
      hν.restrict_family (hp hB)
    have hz : ν.restrict (p ⁻¹' B) (⋃ i, C i)ᶜ = 0 := by
      obtain ⟨J,hJ,hac⟩ := hac
      let : Countable J := hJ.to_subtype
      apply hac
      rw [Measure.sum_apply_of_countable]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      rw [Measure.restrict_apply (MeasurableSet.iUnion hC).compl]
      exact stoppedCells_cover_lifts P hp μ hP hB C hC hd ρ hρ hStop y
    calc
      ν.restrict (p ⁻¹' B) = (ν.restrict (p ⁻¹' B)).restrict (⋃ i, C i) :=
        (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)).symm
      _ = Measure.sum (fun i => ν.restrict (C i ∩ p ⁻¹' B)) := by
        rw [Measure.restrict_iUnion hd hC]
        simp only [Measure.restrict_restrict (hC _)]
  · let D := C i ∩ p ⁻¹' B
    let v := ν.restrict D
    let Q := fun y : StoppedCellLaw P p μ B (C i) => y.1
    let q : StoppedCellLaw P p μ B (C i) := ⟨ρ i,hρ i⟩
    have hD : MeasurableSet D := (hC i).inter (hp hB)
    have hvac : v ≪ ρ i := generatedAC_absolutelyContinuous_of_generators
      (hν.restrict_family hD) (fun y =>
        (stoppedCellLaw_dominates P hp μ hP hB (hC i) (htrace i) q y).absolutelyContinuous)
    let w := baseDensityRow p (μ.restrict B) (ρ i) (v.map p)
    have hwa : w ≪ ρ i := baseDensityRow_AC p _ _ _
    have hma : v.map p ≪ μ.restrict B := (Measure.AbsolutelyContinuous.map hvac hp).trans
      (hρ i).1.2.absolutelyContinuous
    have hwm : w.map p = v.map p := baseDensityRow_map hp (hρ i).1.2 hma
    refine ⟨hvac,?_⟩
    apply measure_eq_of_uniformForcedTrace hp MeasurableSet.univ (htrace i)
      ((CountablyGeneratedAC.generator Q q).trans_ac hvac)
      ((CountablyGeneratedAC.generator Q q).trans_ac hwa)
    · rw [preimage_univ,Measure.restrict_univ]
    · rw [preimage_univ,Measure.restrict_univ]
    · exact hwm.symm

#print axioms stoppedCells_decompose


theorem RankObservedOn.truncate {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : Set (Set S)} {B : Set X} {m n : ℕ}
    (h : RankObservedOn P p μ A B m) (hle : n ≤ m) : RankObservedOn P p μ A B n := by
  obtain ⟨E,hEB,hE,hpos,C,hC,hd,hρ⟩ := h
  let f (i : Fin n) : Fin m := ⟨i.val,i.isLt.trans_le hle⟩
  refine ⟨E,hEB,hE,hpos,C ∘ f,fun i => hC (f i),?_,fun i => hρ (f i)⟩
  intro i j hij
  exact hd (fun h => hij (Fin.ext (congrArg (fun v : Fin m => v.val) h)))

theorem rankLevel_ae_antitone {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : Set (Set S)} {m n : ℕ} {U V : Set X}
    (hm : ObservationRankLevel P p μ A m U)
    (hn : ObservationRankLevel P p μ A n V) (hle : n ≤ m) :
    ∀ᵐ x ∂μ, x ∈ U → x ∈ V := by
  have he : μ (U \ V) = 0 := by
    by_contra hbad
    have hX : MeasurableSet (U \ V) := hm.1.diff hn.1
    have heU : (U \ V) ∩ U = U \ V := inter_eq_left.mpr sdiff_subset
    have hpos : 0 < μ ((U \ V) ∩ U) := by rw [heU]; exact bot_lt_iff_ne_bot.mpr hbad
    have hr := ((hm.2 _ hX).mp hpos).truncate hle
    have hv := (hn.2 _ hX).mpr hr
    have heV : (U \ V) ∩ V = ∅ := by
      ext x
      simp only [mem_inter_iff,Set.mem_sdiff,notMem_empty,iff_false]
      exact fun h => h.1.2 h.2
    rw [heV,measure_empty] at hv
    exact (lt_irrefl _ hv)
  apply ae_iff.mpr
  have heq : {x | ¬(x ∈ U → x ∈ V)} = U \ V := by
    ext x
    simp [Set.mem_sdiff]
  rwa [heq]

theorem nestedRankLevels_exists
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hmA : ∀ C ∈ A, MeasurableSet C) :
    ∃ R : ℕ → Set X, Antitone R ∧ ∀ n, ObservationRankLevel P p μ A n (R n) := by
  classical
  choose Z hZ using (fun n => observationRankLevel_exists P hp μ hP hFull hmA n)
  let R (n : ℕ) := ⋂ j : Fin (n+1), Z j.val
  have hR : Antitone R := by
    intro i j hij x hx
    refine mem_iInter.mpr (fun k => ?_)
    let l : Fin (j+1) := ⟨k.val,k.isLt.trans_le (Nat.succ_le_succ hij)⟩
    exact mem_iInter.mp hx l
  refine ⟨R,hR,fun n => ⟨MeasurableSet.iInter (fun j => (hZ j.val).1),fun B hB => ?_⟩⟩
  have hle (j : Fin (n+1)) : ∀ᵐ x ∂μ, x ∈ Z n → x ∈ Z j.val :=
    rankLevel_ae_antitone (hZ n) (hZ j.val) (Nat.le_of_lt_succ j.isLt)
  have he : R n =ᵐ[μ] Z n := by
    filter_upwards [ae_all_iff.mpr hle] with x hx
    apply propext
    constructor
    · intro h
      exact mem_iInter.mp h (Fin.last n)
    · intro h
      exact mem_iInter.mpr (fun j => hx j h)
  have hBeq : B ∩ R n =ᵐ[μ] B ∩ Z n := by
    filter_upwards [he] with x hx
    exact propext (and_congr_right (fun _ => Iff.of_eq hx))
  rw [measure_congr hBeq]
  exact (hZ n).2 B hB

structure FiniteRankChart (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (B : Set X) (n : ℕ) where
  patch : Set X
  subset : patch ⊆ B
  measurable : MeasurableSet patch
  cell : Fin n → Set S
  cellMeasurable : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  row : Fin n → Measure S
  supported : ∀ i, SupportedBaseRow P p μ patch (cell i) (row i)

def FiniteRankChart.empty (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (B : Set X) (n : ℕ) : FiniteRankChart P p μ B n where
  patch := ∅
  subset := empty_subset B
  measurable := MeasurableSet.empty
  cell := fun _ => ∅
  cellMeasurable := fun _ => MeasurableSet.empty
  disjoint := fun _ _ _ => by simp [Function.onFun]
  row := fun _ => 0
  supported := fun _ => ⟨⟨CountablyGeneratedAC.zero _,
    by rw [Measure.map_zero,Measure.restrict_empty]⟩,by simp⟩

noncomputable def FiniteRankChart.localize {P : Y → Measure S} {p : S → X} (hp : Measurable p)
    {μ : Measure X} {B : Set X} {n : ℕ} (c : FiniteRankChart P p μ B n)
    (E : Set X) (hE : MeasurableSet E) (hle : E ⊆ c.patch) : FiniteRankChart P p μ B n where
  patch := E
  subset := hle.trans c.subset
  measurable := hE
  cell := c.cell
  cellMeasurable := c.cellMeasurable
  disjoint := c.disjoint
  row := fun i => (c.row i).restrict (p ⁻¹' E)
  supported := fun i => (c.supported i).localize hp hE hle

/-- Countably select the active charts, then assign each point to its
first chart. The uncovered set is only base-null, not asserted empty. -/
theorem finiteRankCharts_countable_cover
    (P : Y → Measure S) {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    {B R : Set X} (hB : MeasurableSet B) (hBR : B ⊆ R) {n : ℕ}
    (hR : ObservationRankLevel P p μ {C | MeasurableSet C} n R) :
    ∃ c : ℕ → FiniteRankChart P p μ B n,
      Pairwise (fun i j => Disjoint (c i).patch (c j).patch) ∧
      μ (B \ ⋃ i, (c i).patch) = 0 := by
  classical
  let I := FiniteRankChart P p μ B n
  let V (i : I) := i.patch
  obtain ⟨J,hJ,hJV⟩ := finiteMeasure_countable_essential_cover μ V (fun i => i.measurable)
  let : Countable J := hJ.to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
  let G (i : Option J) : I := i.elim (FiniteRankChart.empty P p μ B n) Subtype.val
  let d (i : ℕ) := G (f i)
  let F (i : ℕ) := (d i).patch
  have hF (i : ℕ) : MeasurableSet (F i) := (d i).measurable
  have hFV : (⋃ i, F i) = ⋃ j : J, V j.1 := by
    change (⋃ i, (fun j => (G j).patch) (f i)) = _
    rw [hf.iUnion_comp (fun j : Option J => (G j).patch)]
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
  have hCover : μ (B \ ⋃ i, F i) = 0 := by
    let E := B \ ⋃ i, F i
    have hE : MeasurableSet E := hB.diff (MeasurableSet.iUnion hF)
    by_contra hn
    have hpos : 0 < μ (E ∩ R) := by
      rw [inter_eq_left.mpr (sdiff_subset.trans hBR)]
      exact bot_lt_iff_ne_bot.mpr hn
    obtain ⟨B',hB'E,hB',hb',C,hC,hd,hρ⟩ := (hR.2 E hE).mp hpos
    choose ρ hρ' using hρ
    let w : I := ⟨B',hB'E.trans sdiff_subset,hB',C,hC,hd,ρ,hρ'⟩
    have heq : V w \ (⋃ j : J, V j.1) = B' := by
      rw [← hFV]
      ext x
      refine ⟨fun he => he.1,fun hx => ⟨hx,(hB'E hx).2⟩⟩
    exact hb'.ne' (heq ▸ hJV w)
  let g (i : ℕ) : I := (d i).localize hp (disjointed F i)
    (MeasurableSet.disjointed hF i) (disjointed_le F i)
  refine ⟨g,disjoint_disjointed F,?_⟩
  change μ (B \ ⋃ i, disjointed F i) = 0
  rwa [iUnion_disjointed]

#print axioms nestedRankLevels_exists
#print axioms finiteRankCharts_countable_cover


/-- Positive normal form on the union of stopped blocks. Each row
has an actual disjoint carrier and its own base trace. -/
structure PositiveSimplexNormalForm (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (L : Set X) (Xj : ℕ → Set X) where
  carrier : ℕ → Set S
  measurableCarrier : ∀ j, MeasurableSet (carrier j)
  disjoint : Pairwise (Function.onFun Disjoint carrier)
  row : ℕ → Measure S
  generated : ∀ j, CountablyGeneratedAC P (row j)
  supported : ∀ j, row j (carrier j)ᶜ = 0
  marginal : ∀ j, (row j).map p = μ.restrict (Xj j)
  trace : ∀ j (C : Set S), MeasurableSet C → ∃ E : Set X,
    MeasurableSet E ∧ C =ᵐ[row j] p ⁻¹' E
  originalDomination : ∀ y j, (P y).restrict (carrier j) ≤ row j
  decompose : ∀ ν : Measure S, CountablyGeneratedAC P ν →
    ν.restrict (p ⁻¹' L) = Measure.sum (fun j => ν.restrict (carrier j))

theorem assemblePositiveSimplex
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ)
    {I : Type*} [Countable I] (n : I → ℕ) (B : I → Set X)
    (c : ∀ t, FiniteRankChart P p μ (B t) (n t))
    (hd : Pairwise (fun t s => Disjoint (c t).patch (c s).patch))
    (hStop : ∀ t, ¬ RankObservedOn P p μ {C | MeasurableSet C} (c t).patch (n t+1)) :
    Nonempty (PositiveSimplexNormalForm P p μ (⋃ t, (c t).patch)
      (fun j => ⋃ t : {t // j < n t}, (c t.1).patch)) := by
  classical
  let J (j : ℕ) := {t : I // j < n t}
  let D (j : ℕ) (t : J j) := (c t.1).cell ⟨j,t.2⟩ ∩ p ⁻¹' (c t.1).patch
  let M (j : ℕ) := ⋃ t : J j, D j t
  let a (j : ℕ) (t : J j) := (c t.1).row ⟨j,t.2⟩
  have hD (j : ℕ) (t : J j) : MeasurableSet (D j t) :=
    ((c t.1).cellMeasurable _).inter (hp (c t.1).measurable)
  have hM (j : ℕ) : MeasurableSet (M j) := MeasurableSet.iUnion (hD j)
  have hSub (j : ℕ) (t : J j) : D j t ⊆ p ⁻¹' (c t.1).patch := inter_subset_right
  have ha (j : ℕ) (t : J j) : SupportedBaseRow P p μ (c t.1).patch ((c t.1).cell ⟨j,t.2⟩) (a j t) :=
    (c t.1).supported _
  have haBase (j : ℕ) (t : J j) : a j t (p ⁻¹' (c t.1).patch)ᶜ = 0 := by
    rw [← preimage_compl,← Measure.map_apply hp (c t.1).measurable.compl,(ha j t).1.2,
      Measure.restrict_apply (c t.1).measurable.compl,compl_inter_self,measure_empty]
  have haD (j : ℕ) (t : J j) : a j t (D j t)ᶜ = 0 := by
    change a j t (((c t.1).cell ⟨j,t.2⟩ ∩ p ⁻¹' (c t.1).patch)ᶜ) = 0
    rw [compl_inter]
    exact measure_union_null (ha j t).2 (haBase j t)
  have haTrace (j : ℕ) (t : J j) :
      UniformForcedTrace (fun y : StoppedCellLaw P p μ (c t.1).patch ((c t.1).cell ⟨j,t.2⟩) => y.1)
        p univ :=
    stoppedCellLaw_forcedTrace P hp μ (c t.1).measurable (c t.1).cell (c t.1).cellMeasurable
      (c t.1).disjoint (c t.1).row (c t.1).supported (hStop t.1) _
  have hdM : Pairwise (Function.onFun Disjoint M) := by
    intro j k hjk
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    obtain ⟨s,hs⟩ := mem_iUnion.mp hw
    by_cases he : t.1 = s.1
    · rcases t with ⟨t,htn⟩
      rcases s with ⟨s,hsn⟩
      change t = s at he
      subst s
      exact disjoint_left.mp ((c t).disjoint (show (⟨j,htn⟩ : Fin (n t)) ≠ ⟨k,hsn⟩
        from fun e => hjk (congrArg Fin.val e))) ht.1 hs.1
    · exact disjoint_left.mp (hd he) ht.2 hs.2
  have hdD (j : ℕ) : Pairwise (Function.onFun Disjoint (D j)) :=
    fun t s h => disjoint_left.mpr fun z hzt hzs =>
      disjoint_left.mp (hd (fun he => h (Subtype.ext he))) hzt.2 hzs.2
  have haDom (y : Y) (j : ℕ) (t : J j) : (P y).restrict (D j t) ≤ a j t :=
    stoppedCellLaw_dominates P hp μ hP (c t.1).measurable ((c t.1).cellMeasurable _) (haTrace j t)
      ⟨a j t,ha j t⟩ y
  refine ⟨⟨M,hM,hdM,(fun j => Measure.sum (a j)),?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    exact CountablyGeneratedAC.sum (fun t => (ha j t).1.1)
  · intro j
    rw [Measure.sum_apply _ (hM j).compl]
    exact ENNReal.tsum_eq_zero.mpr (fun t =>
      measure_mono_null (compl_subset_compl.mpr (subset_iUnion (D j) t)) (haD j t))
  · intro j
    rw [Measure.map_sum hp.aemeasurable,Measure.restrict_iUnion
      (fun t s h => hd (fun e => h (Subtype.ext e))) (fun t => (c t.1).measurable)]
    exact congrArg Measure.sum (funext (fun t => (ha j t).1.2))
  · intro j U hU
    have htrace (t : J j) : ∃ E : Set X, MeasurableSet E ∧ U =ᵐ[a j t] p ⁻¹' E := by
      obtain ⟨E,hE,ht⟩ := (haTrace j t) U hU
      refine ⟨E,hE,?_⟩
      have h := ht ⟨a j t,ha j t⟩
      rwa [preimage_univ,Measure.restrict_univ] at h
    choose E hE ht using htrace
    let H := ⋃ t : J j, (c t.1).patch ∩ E t
    have hH : MeasurableSet H := MeasurableSet.iUnion (fun t => (c t.1).measurable.inter (hE t))
    have he (t : J j) : (p ⁻¹' E t) =ᵐ[a j t] p ⁻¹' H := by
      have hb : ∀ᵐ x ∂a j t, p x ∈ (c t.1).patch := ae_iff.mpr (haBase j t)
      filter_upwards [hb] with x hx
      apply propext
      constructor
      · intro he
        exact mem_iUnion.mpr ⟨t,hx,he⟩
      · intro hh
        obtain ⟨s,hs⟩ := mem_iUnion.mp hh
        have hEq : t = s := by
          by_contra h
          exact disjoint_left.mp (hd (fun he => h (Subtype.ext he))) hx hs.1
        exact hEq.symm ▸ hs.2
    refine ⟨H,hH,ae_eq_set.mpr ⟨?_,?_⟩⟩
    · rw [Measure.sum_apply _ (hU.diff (hp hH))]
      exact ENNReal.tsum_eq_zero.mpr (fun t => (ae_eq_set.mp ((ht t).trans (he t))).1)
    · rw [Measure.sum_apply _ ((hp hH).diff hU)]
      exact ENNReal.tsum_eq_zero.mpr (fun t => (ae_eq_set.mp ((ht t).trans (he t))).2)
  · intro y j
    rw [show M j = ⋃ t : J j, D j t from rfl,Measure.restrict_iUnion (hdD j) (hD j)]
    apply Measure.le_iff.mpr
    intro E hE
    simp only [Measure.sum_apply _ hE]
    exact ENNReal.tsum_le_tsum (fun t => haDom y j t E)
  · intro ν hν
    let F := ⋃ t, (c t).patch
    let Z := p ⁻¹' F \ ⋃ j, M j
    have hF : MeasurableSet F := MeasurableSet.iUnion (fun t => (c t).measurable)
    have hZ : MeasurableSet Z := (hp hF).diff (MeasurableSet.iUnion hM)
    have hl (y : Y) : P y Z = 0 := by
      have hz (t : I) : P y ((⋃ i, (c t).cell i)ᶜ ∩ p ⁻¹' (c t).patch) = 0 :=
        stoppedCells_cover_lifts P hp μ hP (c t).measurable (c t).cell (c t).cellMeasurable
          (c t).disjoint (c t).row (c t).supported (hStop t) y
      apply measure_mono_null _ (measure_iUnion_null hz)
      intro x hx
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx.1
      refine mem_iUnion.mpr ⟨t,?_,ht⟩
      intro hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      exact hx.2 (mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨⟨t,i.isLt⟩,hi,ht⟩⟩)
    have hνZ : ν Z = 0 := by
      obtain ⟨K,hK,hνK⟩ := hν
      let : Countable K := hK.to_subtype
      apply hνK
      rw [Measure.sum_apply _ hZ]
      exact ENNReal.tsum_eq_zero.mpr (fun y => hl y)
    have hVsub : (⋃ j, M j) ⊆ p ⁻¹' F := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨t,ht⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨t.1,ht.2⟩
    have hsame : ν.restrict (p ⁻¹' F) = ν.restrict (⋃ j, M j) := by
      apply Measure.restrict_congr_set
      have heq : (⋃ j, M j) \ p ⁻¹' F = ∅ := by
        ext x
        simp only [Set.mem_sdiff,notMem_empty,iff_false]
        exact fun h => h.2 (hVsub h.1)
      exact ae_eq_set.mpr ⟨hνZ,by rw [heq,measure_empty]⟩
    exact hsame.trans (Measure.restrict_iUnion hdM hM)

#print axioms assemblePositiveSimplex


theorem chartUnion_aeEq_rankStrata (μ : Measure X) (B : ℕ → Set X)
    (E : ℕ → ℕ → Set X) (hE : ∀ n k, E n k ⊆ B n)
    (hz : ∀ n, μ (B n \ ⋃ k, E n k) = 0) (F : ℕ → Prop) :
    (⋃ t : {t : ℕ × ℕ // F t.1}, E t.1.1 t.1.2) =ᵐ[μ] ⋃ n : {n // F n}, B n.1 := by
  apply ae_eq_set.mpr
  constructor
  · have hsub : (⋃ t : {t : ℕ × ℕ // F t.1}, E t.1.1 t.1.2) ⊆ ⋃ n : {n // F n}, B n.1 := by
      intro x hx
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨t.1.1,t.2⟩,hE _ _ ht⟩
    have he : (⋃ t : {t : ℕ × ℕ // F t.1}, E t.1.1 t.1.2) \ (⋃ n : {n // F n}, B n.1) = ∅ := by
      ext x
      simp only [Set.mem_sdiff,notMem_empty,iff_false]
      exact fun h => h.2 (hsub h.1)
    rw [he,measure_empty]
  · apply measure_mono_null _ (measure_iUnion_null hz)
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
    refine mem_iUnion.mpr ⟨n.1,hn,?_⟩
    intro hx'
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx'
    exact hx.2 (mem_iUnion.mpr ⟨⟨(n.1,k),n.2⟩,hk⟩)

theorem generatedAC_map_dominated {P : Y → Measure S} {ν : Measure S}
    (hν : CountablyGeneratedAC P ν) {p : S → X} (hp : Measurable p)
    {μ : Measure X} (hP : ∀ y, (P y).map p = μ) : ν.map p ≪ μ := by
  obtain ⟨J,hJ,hac⟩ := hν
  let : Countable J := hJ.to_subtype
  apply (hac.map hp).trans
  rw [Measure.map_sum hp.aemeasurable]
  intro E hE
  rw [Measure.sum_apply_of_countable]
  exact ENNReal.tsum_eq_zero.mpr (fun j => (hP j).symm ▸ hE)

/-- The exact variable-base positive decomposition of the finite-rank
part; the row index j is zero-based (row j has rank threshold j+1). -/
theorem finiteSimplex_positive (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      let L := ⋃ n, R n \ R (n+1)
      Nonempty (PositiveSimplexNormalForm P p μ L (fun j => L ∩ R (j+1))) := by
  classical
  obtain ⟨R,hR,hLevel⟩ := nestedRankLevels_exists P hp μ hP hFull
    (A := {C | MeasurableSet C}) (fun _ h => h)
  let B (n : ℕ) := R n \ R (n+1)
  let L := ⋃ n, B n
  have hB (n : ℕ) : MeasurableSet (B n) := (hLevel n).1.diff (hLevel (n+1)).1
  have hBdis : Pairwise (Function.onFun Disjoint B) := by
    intro n m h
    apply disjoint_left.mpr
    intro x hn hm
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hn.2 (hR (Nat.succ_le_of_lt hlt) hm.1)
    · exact hm.2 (hR (Nat.succ_le_of_lt hgt) hn.1)
  choose c hcd hc using (fun n => finiteRankCharts_countable_cover P hp μ (hB n)
    (sdiff_subset : B n ⊆ R n) (hLevel n))
  let I := ℕ × ℕ
  let E (n k : ℕ) := (c n k).patch
  let d (t : I) := c t.1 t.2
  have hEsub (n k : ℕ) : E n k ⊆ B n := (c n k).subset
  have hd : Pairwise (fun t s : I => Disjoint (d t).patch (d s).patch) := by
    intro t s h
    rcases t with ⟨n,k⟩
    rcases s with ⟨m,l⟩
    by_cases hm : n = m
    · subst m
      exact hcd n (fun he => h (congrArg (Prod.mk n) he))
    · exact (hBdis hm).mono (hEsub n k) (hEsub m l)
  have hStop (t : I) : ¬ RankObservedOn P p μ {C | MeasurableSet C} (d t).patch (t.1+1) := by
    intro hr
    have hpos := ((hLevel (t.1+1)).2 _ (d t).measurable).mpr hr
    have he : (d t).patch ∩ R (t.1+1) = ∅ := by
      ext x
      simp only [mem_inter_iff,notMem_empty,iff_false]
      exact fun h => ((d t).subset h.1).2 h.2
    rw [he,measure_empty] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨z⟩ := assemblePositiveSimplex P hp μ hP Prod.fst (fun t : I => B t.1) d hd hStop
  let F := ⋃ t : I, (d t).patch
  have hF : F =ᵐ[μ] L := by
    have he : (⋃ t : {t : I // True}, E t.1.1 t.1.2) = F := by
      ext x
      constructor
      · intro h
        obtain ⟨t,ht⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨t.1,ht⟩
      · intro h
        obtain ⟨t,ht⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨t,trivial⟩,ht⟩
    have hL : (⋃ k : {k : ℕ // True}, B k.1) = L := by
      ext x
      constructor
      · intro h
        obtain ⟨t,ht⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨t.1,ht⟩
      · intro h
        obtain ⟨t,ht⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨t,trivial⟩,ht⟩
    have haux := chartUnion_aeEq_rankStrata μ B E hEsub hc (fun _ => True)
    change (⋃ t : {t : I // True}, E t.1.1 t.1.2) =ᵐ[μ] ⋃ k : {k : ℕ // True}, B k.1 at haux
    rwa [he,hL] at haux
  have hX (j : ℕ) : (⋃ t : {t : I // j < t.1}, (d t.1).patch) =ᵐ[μ] L ∩ R (j+1) := by
    have he : (⋃ k : {k : ℕ // j < k}, B k.1) = L ∩ R (j+1) := by
      ext x
      constructor
      · intro h
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact ⟨mem_iUnion.mpr ⟨k.1,hk⟩,hR (Nat.succ_le_of_lt k.2) hk.1⟩
      · intro h
        obtain ⟨k,hk⟩ := mem_iUnion.mp h.1
        have hlt : j < k := by
          by_contra hn
          exact hk.2 (hR (Nat.succ_le_succ (le_of_not_gt hn)) h.2)
        exact mem_iUnion.mpr ⟨⟨k,hlt⟩,hk⟩
    simpa only [he] using chartUnion_aeEq_rankStrata μ B E hEsub hc (fun k => j < k)
  refine ⟨R,hR,hLevel,?_⟩
  refine ⟨⟨z.carrier,z.measurableCarrier,z.disjoint,z.row,z.generated,z.supported,?_,
    z.trace,z.originalDomination,?_⟩⟩
  · intro j
    exact (z.marginal j).trans (Measure.restrict_congr_set (hX j))
  · intro ν hν
    have hc' := generatedAC_map_dominated hν hp hP
    have hh : p ⁻¹' L =ᵐ[ν] p ⁻¹' F :=
      ae_of_ae_map hp.aemeasurable (hc'.ae_eq hF.symm)
    exact (Measure.restrict_congr_set hh).trans (z.decompose ν hν)

#print axioms finiteSimplex_positive

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L : Set X} {Xj : ℕ → Set X}

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.coordinate_ac (z : PositiveSimplexNormalForm P p μ L Xj)
    {ν : Measure S} (hν : CountablyGeneratedAC P ν) (j : ℕ) :
    ν.restrict (z.carrier j) ≪ z.row j :=
  generatedAC_absolutelyContinuous_of_generators
    (hν.restrict_family (z.measurableCarrier j)) (fun y =>
      (z.originalDomination y j).absolutelyContinuous)

theorem PositiveSimplexNormalForm.row_finite (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (j : ℕ) : IsFiniteMeasure (z.row j) :=
  measure_solidHull_finite hp ((z.marginal j).le.trans Measure.restrict_le_self)

omit [IsFiniteMeasure μ] in
/-- The generated band of the actual rows is exactly the restriction
of the original band to the finite-rank base patch. -/
theorem PositiveSimplexNormalForm.generatedBand_iff
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L)
    (ν : Measure S) :
    CountablyGeneratedAC z.row ν ↔ CountablyGeneratedAC P ν ∧ ν.restrict (p ⁻¹' L) = ν := by
  constructor
  · intro hν
    refine ⟨hν.of_generators z.generated,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)⟩
    obtain ⟨J,hJ,hac⟩ := hν
    let : Countable J := hJ.to_subtype
    apply hac
    change (Measure.sum fun j : J => z.row j.1) (p ⁻¹' L)ᶜ = 0
    rw [Measure.sum_apply _ (hp hL).compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [← preimage_compl,← Measure.map_apply hp hL.compl,z.marginal j,Measure.restrict_apply hL.compl]
    have he : Lᶜ ∩ Xj j = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_compl_iff,notMem_empty,iff_false]
      exact fun h => h.1 (hXj j h.2)
    rw [he,measure_empty]
  · rintro ⟨hν,hLν⟩
    rw [← hLν,z.decompose ν hν]
    exact CountablyGeneratedAC.sum (fun j =>
      (CountablyGeneratedAC.generator z.row j).trans_ac (z.coordinate_ac hν j))

noncomputable def PositiveSimplexNormalForm.packPiece (z : PositiveSimplexNormalForm P p μ L Xj)
    (γ : ℕ → Measure X) (j : ℕ) : Measure S :=
  baseDensityRow p (μ.restrict (Xj j)) (z.row j) (γ j)

noncomputable def PositiveSimplexNormalForm.packPositive (z : PositiveSimplexNormalForm P p μ L Xj)
    (γ : ℕ → Measure X) : Measure S := Measure.sum (z.packPiece γ)

noncomputable def PositiveSimplexNormalForm.unpackPositive (z : PositiveSimplexNormalForm P p μ L Xj)
    (ν : Measure S) (j : ℕ) : Measure X := (ν.restrict (z.carrier j)).map p

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.packPiece_ac (z : PositiveSimplexNormalForm P p μ L Xj)
    (γ : ℕ → Measure X) (j : ℕ) : z.packPiece γ j ≪ z.row j := baseDensityRow_AC _ _ _ _

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.packPositive_generated
    (z : PositiveSimplexNormalForm P p μ L Xj) (γ : ℕ → Measure X) :
    CountablyGeneratedAC z.row (z.packPositive γ) :=
  CountablyGeneratedAC.sum (fun j => (CountablyGeneratedAC.generator z.row j).trans_ac (z.packPiece_ac γ j))

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.packPositive_restrict
    (z : PositiveSimplexNormalForm P p μ L Xj) (γ : ℕ → Measure X) (j : ℕ) :
    (z.packPositive γ).restrict (z.carrier j) = z.packPiece γ j := by
  classical
  rw [packPositive,Measure.restrict_sum _ (z.measurableCarrier j)]
  ext1 E hE
  rw [Measure.sum_apply _ hE,tsum_eq_single j]
  · have he : (z.packPiece γ j).restrict (z.carrier j) = z.packPiece γ j :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (z.packPiece_ac γ j (z.supported j)))
    rw [he]
  · intro k h
    have hn : z.row k (z.carrier j) = 0 :=
      measure_mono_null (fun x hx hC => disjoint_left.mp (z.disjoint (Ne.symm h)) hx hC) (z.supported k)
    rw [Measure.restrict_zero_set (z.packPiece_ac γ k hn),Measure.coe_zero,Pi.zero_apply]

theorem PositiveSimplexNormalForm.unpackPositive_pack
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ : ℕ → Measure X) [∀ j, IsFiniteMeasure (γ j)]
    (hγ : ∀ j, γ j ≪ μ.restrict (Xj j)) (j : ℕ) :
    z.unpackPositive (z.packPositive γ) j = γ j := by
  rw [unpackPositive,z.packPositive_restrict]
  exact baseDensityRow_map hp (z.marginal j) (hγ j)

theorem PositiveSimplexNormalForm.packPositive_mass
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ : ℕ → Measure X) [∀ j, IsFiniteMeasure (γ j)]
    (hγ : ∀ j, γ j ≪ μ.restrict (Xj j)) :
    (z.packPositive γ) univ = ∑' j, γ j univ := by
  rw [packPositive,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun j => baseDensityRow_mass hp (z.marginal j) (hγ j))

theorem PositiveSimplexNormalForm.packPositive_marginal
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ : ℕ → Measure X) [∀ j, IsFiniteMeasure (γ j)]
    (hγ : ∀ j, γ j ≪ μ.restrict (Xj j)) :
    (z.packPositive γ).map p = Measure.sum γ := by
  rw [packPositive,Measure.map_sum hp.aemeasurable]
  exact congrArg Measure.sum (funext fun j => baseDensityRow_map hp (z.marginal j) (hγ j))

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackPositive_ac
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    {ν : Measure S} (hν : CountablyGeneratedAC P ν) (j : ℕ) :
    z.unpackPositive ν j ≪ μ.restrict (Xj j) :=
  ((z.coordinate_ac hν j).map hp).trans (z.marginal j).absolutelyContinuous

theorem PositiveSimplexNormalForm.packPositive_unpack
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
    z.packPositive (z.unpackPositive ν) = ν.restrict (p ⁻¹' L) := by
  rw [z.decompose ν hν,packPositive]
  apply congrArg Measure.sum
  funext j
  let v := ν.restrict (z.carrier j)
  let w := z.packPiece (z.unpackPositive ν) j
  let Q : Unit → Measure S := fun _ => z.row j
  have htr : UniformForcedTrace Q p univ := by
    intro C hC
    obtain ⟨E,hE,he⟩ := z.trace j C hC
    exact ⟨E,hE,fun _ => by simpa only [Q,preimage_univ,Measure.restrict_univ] using he⟩
  have hwa : w ≪ z.row j := z.packPiece_ac _ _
  have hva : v ≪ z.row j := z.coordinate_ac hν j
  apply measure_eq_of_uniformForcedTrace hp MeasurableSet.univ htr
    ((CountablyGeneratedAC.generator Q ()).trans_ac hwa)
    ((CountablyGeneratedAC.generator Q ()).trans_ac hva)
  · rw [preimage_univ,Measure.restrict_univ]
  · rw [preimage_univ,Measure.restrict_univ]
  · let : IsFiniteMeasure (z.unpackPositive ν j) := by
      unfold unpackPositive
      infer_instance
    exact baseDensityRow_map hp (z.marginal j) (z.unpackPositive_ac hp hν j)

theorem PositiveSimplexNormalForm.packPositive_singular
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ δ : ℕ → Measure X) [∀ j, IsFiniteMeasure (γ j)] [∀ j, IsFiniteMeasure (δ j)]
    (hγ : ∀ j, γ j ≪ μ.restrict (Xj j)) (hδ : ∀ j, δ j ≪ μ.restrict (Xj j))
    (h : ∀ j, γ j ⟂ₘ δ j) :
    z.packPositive γ ⟂ₘ z.packPositive δ := by
  apply Measure.MutuallySingular.sum_left.mpr
  intro j
  apply Measure.MutuallySingular.sum_right.mpr
  intro k
  by_cases he : j = k
  · subst k
    obtain ⟨E,hE,hγ0,hδ0⟩ := h j
    refine ⟨p ⁻¹' E,hp hE,?_,?_⟩
    · rw [← Measure.map_apply hp hE]
      exact (congrArg (fun v : Measure X => v E) (baseDensityRow_map hp (z.marginal j) (hγ j))).trans hγ0
    · rw [← preimage_compl,← Measure.map_apply hp hE.compl]
      exact (congrArg (fun v : Measure X => v Eᶜ) (baseDensityRow_map hp (z.marginal j) (hδ j))).trans hδ0
  · refine ⟨(z.carrier j)ᶜ,(z.measurableCarrier j).compl,z.packPiece_ac γ j (z.supported j),?_⟩
    rw [compl_compl]
    exact z.packPiece_ac δ k (measure_mono_null (fun x hx hC => disjoint_left.mp (z.disjoint he) hx hC)
      (z.supported k))

#print axioms PositiveSimplexNormalForm.generatedBand_iff
#print axioms PositiveSimplexNormalForm.packPositive_unpack
#print axioms PositiveSimplexNormalForm.packPositive_singular

/-- The usual ℓ¹ direct sum, in the equivalent signed-density
coordinates on the base. The bound is the sum of the L¹ masses. -/
def SimplexSignedWeights (μ : Measure X) (Xj : ℕ → Set X) (γ : ℕ → SignedMeasure X) : Prop :=
  (∀ j, (γ j).totalVariation ≪ μ.restrict (Xj j)) ∧
    (∑' j, (γ j).totalVariation univ) < ∞

omit [IsFiniteMeasure μ] in
private theorem simplexParts_ac {γ : ℕ → SignedMeasure X}
    (h : SimplexSignedWeights μ Xj γ) (j : ℕ) :
    (γ j).toJordanDecomposition.posPart ≪ μ.restrict (Xj j) ∧
      (γ j).toJordanDecomposition.negPart ≪ μ.restrict (Xj j) := by
  refine ⟨?_ , ?_⟩
  · exact (Measure.le_add_right le_rfl : (γ j).toJordanDecomposition.posPart ≤ (γ j).totalVariation).absolutelyContinuous.trans (h.1 j)
  · exact (Measure.le_add_left le_rfl : (γ j).toJordanDecomposition.negPart ≤ (γ j).totalVariation).absolutelyContinuous.trans (h.1 j)

theorem PositiveSimplexNormalForm.pack_parts_finite (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) {γ : ℕ → SignedMeasure X} (h : SimplexSignedWeights μ Xj γ) :
    IsFiniteMeasure (z.packPositive (fun j => (γ j).toJordanDecomposition.posPart)) ∧
      IsFiniteMeasure (z.packPositive (fun j => (γ j).toJordanDecomposition.negPart)) := by
  constructor
  · constructor
    rw [z.packPositive_mass hp _ (fun j => (simplexParts_ac h j).1)]
    exact (ENNReal.tsum_le_tsum (fun j => (Measure.le_add_right le_rfl :
      (γ j).toJordanDecomposition.posPart ≤ (γ j).totalVariation) univ)).trans_lt h.2
  · constructor
    rw [z.packPositive_mass hp _ (fun j => (simplexParts_ac h j).2)]
    exact (ENNReal.tsum_le_tsum (fun j => (Measure.le_add_left le_rfl :
      (γ j).toJordanDecomposition.negPart ≤ (γ j).totalVariation) univ)).trans_lt h.2

noncomputable def PositiveSimplexNormalForm.packSignedVal (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (γ : ℕ → SignedMeasure X) (h : SimplexSignedWeights μ Xj γ) : SignedMeasure S :=
  letI : IsFiniteMeasure (z.packPositive (fun j => (γ j).toJordanDecomposition.posPart)) := (z.pack_parts_finite hp h).1
  letI : IsFiniteMeasure (z.packPositive (fun j => (γ j).toJordanDecomposition.negPart)) := (z.pack_parts_finite hp h).2
  (z.packPositive (fun j => (γ j).toJordanDecomposition.posPart)).toSignedMeasure -
    (z.packPositive (fun j => (γ j).toJordanDecomposition.negPart)).toSignedMeasure

theorem PositiveSimplexNormalForm.packSignedVal_Jordan (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (γ : ℕ → SignedMeasure X) (h : SimplexSignedWeights μ Xj γ) :
    (z.packSignedVal hp γ h).toJordanDecomposition.posPart =
      z.packPositive (fun j => (γ j).toJordanDecomposition.posPart) ∧
    (z.packSignedVal hp γ h).toJordanDecomposition.negPart =
      z.packPositive (fun j => (γ j).toJordanDecomposition.negPart) := by
  let a (j : ℕ) := (γ j).toJordanDecomposition.posPart
  let b (j : ℕ) := (γ j).toJordanDecomposition.negPart
  let : IsFiniteMeasure (z.packPositive a) := (z.pack_parts_finite hp h).1
  let : IsFiniteMeasure (z.packPositive b) := (z.pack_parts_finite hp h).2
  let J : JordanDecomposition S := ⟨z.packPositive a,z.packPositive b,
    z.packPositive_singular hp a b (fun j => (simplexParts_ac h j).1)
      (fun j => (simplexParts_ac h j).2) (fun j => (γ j).toJordanDecomposition.mutuallySingular)⟩
  have he : (z.packSignedVal hp γ h).toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq rfl
  exact ⟨congrArg JordanDecomposition.posPart he,congrArg JordanDecomposition.negPart he⟩

theorem PositiveSimplexNormalForm.packSignedVal_mass
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (γ : ℕ → SignedMeasure X) (h : SimplexSignedWeights μ Xj γ) :
    (z.packSignedVal hp γ h).totalVariation univ = ∑' j, (γ j).totalVariation univ := by
  obtain ⟨hpos,hneg⟩ := z.packSignedVal_Jordan hp γ h
  change ((z.packSignedVal hp γ h).toJordanDecomposition.posPart +
    (z.packSignedVal hp γ h).toJordanDecomposition.negPart) univ = _
  rw [hpos,hneg,Measure.add_apply,
    z.packPositive_mass hp _ (fun j => (simplexParts_ac h j).1),
    z.packPositive_mass hp _ (fun j => (simplexParts_ac h j).2),
    ← ENNReal.tsum_add]
  exact tsum_congr (fun j => (Measure.add_apply _ _ _).symm)

theorem PositiveSimplexNormalForm.packSignedVal_mem (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (γ : ℕ → SignedMeasure X) (h : SimplexSignedWeights μ Xj γ) :
    z.packSignedVal hp γ h ∈ signedGeneratedBand z.row := by
  apply (signed_parts_sum z.row _).mpr
  rw [(z.packSignedVal_Jordan hp γ h).1,(z.packSignedVal_Jordan hp γ h).2]
  exact ⟨z.packPositive_generated _,z.packPositive_generated _⟩

omit [IsFiniteMeasure μ] in
/-- No cancellation occurs when a singular pair is read on a coordinate:
all original events have a common base trace for the corresponding row. -/
theorem PositiveSimplexNormalForm.unpackPositive_singular (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) {ν η : Measure S}
    (hν : CountablyGeneratedAC P ν) (hη : CountablyGeneratedAC P η)
    (h : ν ⟂ₘ η) (j : ℕ) :
    z.unpackPositive ν j ⟂ₘ z.unpackPositive η j := by
  obtain ⟨U,hU,hν0,hη0⟩ := h
  obtain ⟨E,hE,he⟩ := z.trace j U hU
  let v := ν.restrict (z.carrier j)
  let w := η.restrict (z.carrier j)
  have hv : v (p ⁻¹' E) = 0 := by
    rw [← measure_congr ((z.coordinate_ac hν j).ae_eq he)]
    exact Measure.restrict_le_self.absolutelyContinuous hν0
  have hw : w (p ⁻¹' E)ᶜ = 0 := by
    have hh : Uᶜ =ᵐ[w] (p ⁻¹' E)ᶜ := by
      filter_upwards [(z.coordinate_ac hη j).ae_eq he] with x hx
      exact propext (not_congr (Iff.of_eq hx))
    rw [← measure_congr hh]
    exact Measure.restrict_le_self.absolutelyContinuous hη0
  refine ⟨E,hE,?_ ,?_⟩
  · rw [unpackPositive,Measure.map_apply hp hE]; exact hv
  · rw [unpackPositive,Measure.map_apply hp hE.compl,preimage_compl]; exact hw

noncomputable def PositiveSimplexNormalForm.unpackSignedVal (z : PositiveSimplexNormalForm P p μ L Xj)
    (ν : SignedMeasure S) (j : ℕ) : SignedMeasure X :=
  letI : IsFiniteMeasure (z.unpackPositive ν.toJordanDecomposition.posPart j) := by unfold unpackPositive; infer_instance
  letI : IsFiniteMeasure (z.unpackPositive ν.toJordanDecomposition.negPart j) := by unfold unpackPositive; infer_instance
  (z.unpackPositive ν.toJordanDecomposition.posPart j).toSignedMeasure -
    (z.unpackPositive ν.toJordanDecomposition.negPart j).toSignedMeasure

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackSignedVal_Jordan
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p) (ν : SignedMeasure S)
    (hν : CountablyGeneratedAC P ν.totalVariation) (j : ℕ) :
    (z.unpackSignedVal ν j).toJordanDecomposition.posPart =
      z.unpackPositive ν.toJordanDecomposition.posPart j ∧
    (z.unpackSignedVal ν j).toJordanDecomposition.negPart =
      z.unpackPositive ν.toJordanDecomposition.negPart j := by
  have hs := (signed_parts_sum P ν).mp hν
  let a := z.unpackPositive ν.toJordanDecomposition.posPart j
  let b := z.unpackPositive ν.toJordanDecomposition.negPart j
  let : IsFiniteMeasure a := by unfold a unpackPositive; infer_instance
  let : IsFiniteMeasure b := by unfold b unpackPositive; infer_instance
  let J : JordanDecomposition X := ⟨a,b,z.unpackPositive_singular hp hs.1 hs.2
    ν.toJordanDecomposition.mutuallySingular j⟩
  have he : (z.unpackSignedVal ν j).toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq rfl
  exact ⟨congrArg JordanDecomposition.posPart he,congrArg JordanDecomposition.negPart he⟩

#print axioms PositiveSimplexNormalForm.packSignedVal_mass
#print axioms PositiveSimplexNormalForm.packSignedVal_mem
#print axioms PositiveSimplexNormalForm.unpackSignedVal_Jordan

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackPositive_sumMass
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    {ν : Measure S} (hν : CountablyGeneratedAC P ν) :
    (∑' j, z.unpackPositive ν j univ) = ν.restrict (p ⁻¹' L) univ := by
  have he := congrArg (fun r : Measure S => r univ) (z.decompose ν hν)
  rw [Measure.sum_apply _ MeasurableSet.univ] at he
  simpa only [unpackPositive,Measure.map_apply hp MeasurableSet.univ,preimage_univ] using he.symm

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackSignedVal_valid
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (ν : SignedMeasure S) (hν : CountablyGeneratedAC P ν.totalVariation) :
    SimplexSignedWeights μ Xj (z.unpackSignedVal ν) := by
  obtain ⟨hpos,hneg⟩ := (signed_parts_sum P ν).mp hν
  have hTV (j : ℕ) : (z.unpackSignedVal ν j).totalVariation =
      z.unpackPositive ν.toJordanDecomposition.posPart j +
      z.unpackPositive ν.toJordanDecomposition.negPart j := by
    change (z.unpackSignedVal ν j).toJordanDecomposition.posPart +
      (z.unpackSignedVal ν j).toJordanDecomposition.negPart = _
    rw [(z.unpackSignedVal_Jordan hp ν hν j).1,(z.unpackSignedVal_Jordan hp ν hν j).2]
  refine ⟨fun j => ?_,?_⟩
  · rw [hTV j]
    exact (z.unpackPositive_ac hp hpos j).add_left (z.unpackPositive_ac hp hneg j)
  · simp_rw [hTV,Measure.add_apply]
    rw [ENNReal.tsum_add,z.unpackPositive_sumMass hp hpos,z.unpackPositive_sumMass hp hneg]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,measure_lt_top _ _⟩

theorem PositiveSimplexNormalForm.unpackSignedVal_pack
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ : ℕ → SignedMeasure X) (hγ : SimplexSignedWeights μ Xj γ) :
    z.unpackSignedVal (z.packSignedVal hp γ hγ) = γ := by
  funext j
  let ν := z.packSignedVal hp γ hγ
  have hν : CountablyGeneratedAC P ν.totalVariation :=
    (z.packSignedVal_mem hp γ hγ).of_generators z.generated
  have hj := z.unpackSignedVal_Jordan hp ν hν j
  have hp' : (z.unpackSignedVal ν j).toJordanDecomposition.posPart =
      (γ j).toJordanDecomposition.posPart := by
    rw [hj.1,show ν = z.packSignedVal hp γ hγ from rfl,
      (z.packSignedVal_Jordan hp γ hγ).1,z.unpackPositive_pack hp _ (fun i => (simplexParts_ac hγ i).1)]
  have hn' : (z.unpackSignedVal ν j).toJordanDecomposition.negPart =
      (γ j).toJordanDecomposition.negPart := by
    rw [hj.2,show ν = z.packSignedVal hp γ hγ from rfl,
      (z.packSignedVal_Jordan hp γ hγ).2,z.unpackPositive_pack hp _ (fun i => (simplexParts_ac hγ i).2)]
  exact (signed_eq_diff_parts _).trans
    ((congrArg₂ (· - ·) (finite_signed_conversion_congr hp') (finite_signed_conversion_congr hn')).trans
      (signed_eq_diff_parts _).symm)

theorem PositiveSimplexNormalForm.packSignedVal_unpack
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L) (ν : SignedMeasure S)
    (hν : CountablyGeneratedAC z.row ν.totalVariation) :
    let h := z.unpackSignedVal_valid hp ν (hν.of_generators z.generated)
    z.packSignedVal hp (z.unpackSignedVal ν) h = ν := by
  intro h
  have hνP := hν.of_generators z.generated
  have hparts := (signed_parts_sum z.row ν).mp hν
  obtain ⟨hpP,hpL⟩ := (z.generatedBand_iff hp hL hXj _).mp hparts.1
  obtain ⟨hnP,hnL⟩ := (z.generatedBand_iff hp hL hXj _).mp hparts.2
  have ha : z.packPositive (fun j => (z.unpackSignedVal ν j).toJordanDecomposition.posPart) =
      ν.toJordanDecomposition.posPart := by
    simp_rw [(z.unpackSignedVal_Jordan hp ν hνP _).1]
    exact (z.packPositive_unpack hp _ hpP).trans hpL
  have hb : z.packPositive (fun j => (z.unpackSignedVal ν j).toJordanDecomposition.negPart) =
      ν.toJordanDecomposition.negPart := by
    simp_rw [(z.unpackSignedVal_Jordan hp ν hνP _).2]
    exact (z.packPositive_unpack hp _ hnP).trans hnL
  let : IsFiniteMeasure (z.packPositive (fun j => (z.unpackSignedVal ν j).toJordanDecomposition.posPart)) :=
    (z.pack_parts_finite hp h).1
  let : IsFiniteMeasure (z.packPositive (fun j => (z.unpackSignedVal ν j).toJordanDecomposition.negPart)) :=
    (z.pack_parts_finite hp h).2
  exact (congrArg₂ (· - ·) (finite_signed_conversion_congr ha) (finite_signed_conversion_congr hb)).trans
    (signed_eq_diff_parts ν).symm

/-- The exact two-sided signed row normal form. No spatial point
selector or disintegration is used in either direction. -/
noncomputable def PositiveSimplexNormalForm.signedRowEquiv
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L) :
    {γ // SimplexSignedWeights μ Xj γ} ≃ signedGeneratedBand z.row where
  toFun γ := ⟨z.packSignedVal hp γ.1 γ.2,z.packSignedVal_mem hp γ.1 γ.2⟩
  invFun ν := ⟨z.unpackSignedVal ν.1,z.unpackSignedVal_valid hp ν.1 (ν.2.of_generators z.generated)⟩
  left_inv γ := Subtype.ext (z.unpackSignedVal_pack hp γ.1 γ.2)
  right_inv ν := Subtype.ext (z.packSignedVal_unpack hp hL hXj ν.1 ν.2)

#print axioms PositiveSimplexNormalForm.signedRowEquiv

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackSignedVal_eq_readout
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (ν : SignedMeasure S) (j : ℕ) :
    z.unpackSignedVal ν j = (ν.restrict (z.carrier j)).map p := by
  ext1 E hE
  have hK := z.measurableCarrier j
  let a := z.unpackPositive ν.toJordanDecomposition.posPart j
  let b := z.unpackPositive ν.toJordanDecomposition.negPart j
  let : IsFiniteMeasure a := by unfold a unpackPositive; infer_instance
  let : IsFiniteMeasure b := by unfold b unpackPositive; infer_instance
  change (a.toSignedMeasure - b.toSignedMeasure) E = _
  rw [_root_.sub_apply,Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE,VectorMeasure.map_apply _ hp hE,
    VectorMeasure.restrict_apply _ hK (hp hE),
    SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ ((hp hE).inter hK)]
  simp only [a,b,unpackPositive,Measure.real,Measure.map_apply hp hE,Measure.restrict_apply (hp hE)]

noncomputable def PositiveSimplexNormalForm.unpackSignedLinear
    (z : PositiveSimplexNormalForm P p μ L Xj) : SignedMeasure S →ₗ[ℝ] (ℕ → SignedMeasure X) :=
  LinearMap.pi (fun j => (VectorMeasure.mapₗ p).comp (VectorMeasure.restrictₗ (z.carrier j)))

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackSignedLinear_apply
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p) (ν : SignedMeasure S) :
    z.unpackSignedLinear ν = z.unpackSignedVal ν := by
  funext j
  exact (z.unpackSignedVal_eq_readout hp ν j).symm

/-- This is the actual ℓ¹ coordinate submodule, not a finite-support
algebraic sum. Closure is inherited through the two-sided row map. -/
def PositiveSimplexNormalForm.signedWeightSubmodule
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p) :
    Submodule ℝ (ℕ → SignedMeasure X) where
  carrier := {γ | SimplexSignedWeights μ Xj γ}
  zero_mem' := by
    change SimplexSignedWeights μ Xj 0
    have h : CountablyGeneratedAC P (0 : SignedMeasure S).totalVariation := by
      rw [SignedMeasure.totalVariation_zero]
      exact CountablyGeneratedAC.zero P
    have h0 := z.unpackSignedVal_valid hp 0 h
    rwa [← z.unpackSignedLinear_apply hp,map_zero] at h0
  add_mem' := by
    intro γ δ hγ hδ
    let u := z.packSignedVal hp γ hγ
    let v := z.packSignedVal hp δ hδ
    have hu := (z.packSignedVal_mem hp γ hγ).of_generators z.generated
    have hv := (z.packSignedVal_mem hp δ hδ).of_generators z.generated
    have h := z.unpackSignedVal_valid hp (u+v) (signed_generated_add P hu hv)
    change SimplexSignedWeights μ Xj (γ+δ)
    rw [← z.unpackSignedVal_pack hp γ hγ, ← z.unpackSignedVal_pack hp δ hδ]
    change SimplexSignedWeights μ Xj (z.unpackSignedVal u + z.unpackSignedVal v)
    rw [← z.unpackSignedLinear_apply hp,← z.unpackSignedLinear_apply hp,← map_add]
    rwa [z.unpackSignedLinear_apply hp]
  smul_mem' := by
    intro c γ hγ
    let u := z.packSignedVal hp γ hγ
    have hu := (z.packSignedVal_mem hp γ hγ).of_generators z.generated
    have h := z.unpackSignedVal_valid hp (c • u) (signed_generated_smul P c hu)
    change SimplexSignedWeights μ Xj (c • γ)
    rw [← z.unpackSignedVal_pack hp γ hγ]
    change SimplexSignedWeights μ Xj (c • z.unpackSignedVal u)
    rw [← z.unpackSignedLinear_apply hp,← map_smul,z.unpackSignedLinear_apply hp]
    exact h

noncomputable def PositiveSimplexNormalForm.signedRowLinearEquiv
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L) :
    signedGeneratedBand z.row ≃ₗ[ℝ] z.signedWeightSubmodule hp where
  toEquiv := (z.signedRowEquiv hp hL hXj).symm
  map_add' a b := by
    apply Subtype.ext
    change z.unpackSignedVal (a.1+b.1) = z.unpackSignedVal a.1 + z.unpackSignedVal b.1
    simp only [← z.unpackSignedLinear_apply hp,map_add]
  map_smul' c a := by
    apply Subtype.ext
    change z.unpackSignedVal (c • a.1) = c • z.unpackSignedVal a.1
    simp only [← z.unpackSignedLinear_apply hp,map_smul]

private theorem signedMeasure_nonneg_iff_negativePart_eq_zero (ν : SignedMeasure S) :
    0 ≤ ν ↔ ν.toJordanDecomposition.negPart = 0 := by
  constructor
  · intro h
    let h' := (VectorMeasure.le_restrict_univ_iff_le _ _).mpr h
    let a := ν.toMeasureOfZeroLE univ MeasurableSet.univ h'
    let J : JordanDecomposition S := ⟨a,0,Measure.MutuallySingular.zero_right⟩
    have he : ν.toJordanDecomposition = J := by
      apply SignedMeasure.toJordanDecomposition_eq
      symm
      change a.toSignedMeasure - (0 : Measure S).toSignedMeasure = ν
      rw [Measure.toSignedMeasure_zero,sub_zero]
      exact SignedMeasure.toMeasureOfZeroLE_toSignedMeasure ν h'
    exact congrArg JordanDecomposition.negPart he
  · intro h
    have he : ν = ν.toJordanDecomposition.posPart.toSignedMeasure :=
      (signed_eq_diff_parts ν).trans (by simp [h])
    rw [he]
    exact Measure.zero_le_toSignedMeasure _

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackSignedVal_nonneg_iff
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (ν : signedGeneratedBand z.row) :
    (∀ j, 0 ≤ z.unpackSignedVal ν.1 j) ↔ 0 ≤ ν.1 := by
  have hν := ν.2.of_generators z.generated
  have hn := ((signed_parts_sum z.row ν.1).mp ν.2).2
  constructor
  · intro h
    apply (signedMeasure_nonneg_iff_negativePart_eq_zero _).mpr
    have hcoord (j : ℕ) : z.unpackPositive ν.1.toJordanDecomposition.negPart j = 0 :=
      (z.unpackSignedVal_Jordan hp ν.1 hν j).2.symm.trans
        ((signedMeasure_nonneg_iff_negativePart_eq_zero _).mp (h j))
    have hall : ν.1.toJordanDecomposition.negPart univ = 0 := by
      -- Since the negative part is in the row band, it has no mass outside
      -- the union of its carriers, irrespective of the ambient topology.
      have hcov : MeasurableSet (⋃ j, z.carrier j)ᶜ := by
        exact (MeasurableSet.iUnion z.measurableCarrier).compl
      have hz : ν.1.toJordanDecomposition.negPart (⋃ j, z.carrier j)ᶜ = 0 := by
        obtain ⟨J,hJ,hac⟩ := hn
        let : Countable J := hJ.to_subtype
        apply hac
        rw [Measure.sum_apply _ hcov]
        exact ENNReal.tsum_eq_zero.mpr (fun j => measure_mono_null
          (compl_subset_compl.mpr (subset_iUnion z.carrier j.1)) (z.supported j.1))
      have he : ν.1.toJordanDecomposition.negPart =
          Measure.sum (fun j => ν.1.toJordanDecomposition.negPart.restrict (z.carrier j)) := by
        rw [← Measure.restrict_iUnion z.disjoint z.measurableCarrier]
        exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)).symm
      rw [he,Measure.sum_apply _ MeasurableSet.univ]
      exact ENNReal.tsum_eq_zero.mpr (fun j => by
        have hh := congrArg (fun r : Measure X => r univ) (hcoord j)
        rw [unpackPositive, Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.coe_zero,Pi.zero_apply] at hh
        exact hh)
    exact Measure.measure_univ_eq_zero.mp hall
  · intro h j
    have hz := (signedMeasure_nonneg_iff_negativePart_eq_zero _).mp h
    apply (signedMeasure_nonneg_iff_negativePart_eq_zero _).mpr
    rw [(z.unpackSignedVal_Jordan hp ν.1 hν j).2,hz,unpackPositive,Measure.restrict_zero,Measure.map_zero]

theorem PositiveSimplexNormalForm.signedRowLinearEquiv_order
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L) (a b : signedGeneratedBand z.row) :
    (z.signedRowLinearEquiv hp hL hXj a).1 ≤ (z.signedRowLinearEquiv hp hL hXj b).1 ↔ a.1 ≤ b.1 := by
  change (∀ j, z.unpackSignedVal a.1 j ≤ z.unpackSignedVal b.1 j) ↔ a.1 ≤ b.1
  have he : z.unpackSignedVal b.1 - z.unpackSignedVal a.1 = z.unpackSignedVal (b-a).1 := by
    simp only [← z.unpackSignedLinear_apply hp,Submodule.coe_sub,map_sub]
  calc
    (∀ j, z.unpackSignedVal a.1 j ≤ z.unpackSignedVal b.1 j) ↔
        (∀ j, 0 ≤ (z.unpackSignedVal b.1 - z.unpackSignedVal a.1) j) :=
      forall_congr' (fun _ => sub_nonneg.symm)
    _ ↔ (∀ j, 0 ≤ z.unpackSignedVal (b-a).1 j) := by rw [he]
    _ ↔ 0 ≤ (b-a).1 := z.unpackSignedVal_nonneg_iff hp (b-a)
    _ ↔ a.1 ≤ b.1 := sub_nonneg

#print axioms PositiveSimplexNormalForm.signedRowLinearEquiv
#print axioms PositiveSimplexNormalForm.signedRowLinearEquiv_order

private theorem signedDensity_variation_measurable {ν : Measure X} {f : X → ℝ}
    (hf : Measurable f) (hi : Integrable f ν) :
    (SignedMeasure.totalVariation (ν.withDensityᵥ f)) univ = ∫⁻ x, ENNReal.ofReal |f x| ∂ν := by
  let a := ν.withDensity (fun x => ENNReal.ofReal (f x))
  let b := ν.withDensity (fun x => ENNReal.ofReal (-f x))
  let : IsFiniteMeasure a := isFiniteMeasure_withDensity_ofReal hi.2
  let : IsFiniteMeasure b := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have ha : Measurable (fun x => ENNReal.ofReal (f x)) := hf.ennreal_ofReal
  have hb : Measurable (fun x => ENNReal.ofReal (-f x)) := hf.neg.ennreal_ofReal
  let E := {x | f x ≤ 0}
  have hE : MeasurableSet E := measurableSet_le hf measurable_const
  have hd : a ⟂ₘ b := by
    refine ⟨E,hE,?_ ,?_⟩
    · change ν.withDensity (fun x => ENNReal.ofReal (f x)) E = 0
      rw [withDensity_apply_eq_zero ha]
      have he : {x | ENNReal.ofReal (f x) ≠ 0} ∩ E = ∅ := by
        ext x
        simp only [E,mem_inter_iff,mem_ofPred_eq,notMem_empty,iff_false]
        exact fun h => h.1 (ENNReal.ofReal_eq_zero.mpr h.2)
      rw [he,measure_empty]
    · change ν.withDensity (fun x => ENNReal.ofReal (-f x)) Eᶜ = 0
      rw [withDensity_apply_eq_zero hb]
      have he : {x | ENNReal.ofReal (-f x) ≠ 0} ∩ Eᶜ = ∅ := by
        ext x
        simp only [E,mem_compl_iff,mem_inter_iff,mem_ofPred_eq,notMem_empty,iff_false]
        exact fun h => h.1 (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_lt (lt_of_not_ge h.2))))
      rw [he,measure_empty]
  let J : JordanDecomposition X := ⟨a,b,hd⟩
  have hj : (SignedMeasure.toJordanDecomposition (ν.withDensityᵥ f)) = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    exact withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi
  change ((SignedMeasure.toJordanDecomposition (ν.withDensityᵥ f)).posPart +
    (SignedMeasure.toJordanDecomposition (ν.withDensityᵥ f)).negPart) univ = _
  rw [hj]
  change (a+b) univ = _
  rw [Measure.add_apply]
  simp only [a,b,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← lintegral_add_left ha]
  apply lintegral_congr
  intro x
  by_cases h : 0 ≤ f x
  · rw [abs_of_nonneg h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),add_zero]
  · have he : f x ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos he,ENNReal.ofReal_eq_zero.mpr he,zero_add]

theorem signedDensity_variation_univ {ν : Measure X} {f : X → ℝ} (h : Integrable f ν) :
    (SignedMeasure.totalVariation (ν.withDensityᵥ f)) univ = ∫⁻ x, ENNReal.ofReal |f x| ∂ν := by
  let g := h.1.mk f
  have hg : Measurable g := h.1.measurable_mk
  have he : f =ᵐ[ν] g := h.1.ae_eq_mk
  have he' : ν.withDensityᵥ f = ν.withDensityᵥ g := WithDensityᵥEq.congr_ae he
  rw [he',signedDensity_variation_measurable hg (h.congr he)]
  exact lintegral_congr_ae (he.symm.fun_comp (fun x => ENNReal.ofReal |x|))

/-- The row-weight type is literally the countable ℓ¹ sum of
base L¹ densities, modulo coordinatewise almost-everywhere equality. -/
theorem simplexSignedWeights_iff_L1 (γ : ℕ → SignedMeasure X) :
    SimplexSignedWeights μ Xj γ ↔ ∃ f : ℕ → X → ℝ,
      (∀ j, Integrable (f j) (μ.restrict (Xj j))) ∧
      (∀ j, (μ.restrict (Xj j)).withDensityᵥ (f j) = γ j) ∧
      (∑' j, ∫⁻ x, ENNReal.ofReal |f j x| ∂(μ.restrict (Xj j))) < ∞ := by
  constructor
  · intro hγ
    let f (j : ℕ) := (γ j).rnDeriv (μ.restrict (Xj j))
    have hf (j : ℕ) := SignedMeasure.integrable_rnDeriv (γ j) (μ.restrict (Xj j))
    have he (j : ℕ) : (μ.restrict (Xj j)).withDensityᵥ (f j) = γ j := by
      apply SignedMeasure.withDensityᵥ_rnDeriv_eq
      apply (SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr
      have hc : (μ.restrict (Xj j)).toENNRealVectorMeasure.ennrealToMeasure = μ.restrict (Xj j) :=
        VectorMeasure.equivMeasure.right_inv _
      rw [hc]
      exact hγ.1 j
    refine ⟨f,hf,he,?_⟩
    have hn (j : ℕ) : (∫⁻ x, ENNReal.ofReal |f j x| ∂μ.restrict (Xj j)) = (γ j).totalVariation univ :=
      (signedDensity_variation_univ (hf j)).symm.trans (congrArg (fun s : SignedMeasure X => s.totalVariation univ) (he j))
    simpa only [hn] using hγ.2
  · rintro ⟨f,hf,he,hs⟩
    refine ⟨fun j => ?_,?_⟩
    · have h := (μ.restrict (Xj j)).withDensityᵥ_absolutelyContinuous (f j)
      have hc : (μ.restrict (Xj j)).toENNRealVectorMeasure.ennrealToMeasure = μ.restrict (Xj j) :=
        VectorMeasure.equivMeasure.right_inv _
      rw [he j,SignedMeasure.absolutelyContinuous_ennreal_iff,hc] at h
      exact h
    · simpa only [← signedDensity_variation_univ (hf _),he] using hs

theorem PositiveSimplexNormalForm.packSignedVal_marginal_apply
    (z : PositiveSimplexNormalForm P p μ L Xj) (hp : Measurable p)
    (γ : ℕ → SignedMeasure X) (hγ : SimplexSignedWeights μ Xj γ)
    {E : Set X} (hE : MeasurableSet E) : ((z.packSignedVal hp γ hγ).map p) E = ∑' j, γ j E := by
  let a (j : ℕ) := (γ j).toJordanDecomposition.posPart
  let b (j : ℕ) := (γ j).toJordanDecomposition.negPart
  let : IsFiniteMeasure (z.packPositive a) := (z.pack_parts_finite hp hγ).1
  let : IsFiniteMeasure (z.packPositive b) := (z.pack_parts_finite hp hγ).2
  have hA : (z.packPositive a) (p ⁻¹' E) = ∑' j, a j E := by
    rw [← Measure.map_apply hp hE,z.packPositive_marginal hp _ (fun j => (simplexParts_ac hγ j).1),
      Measure.sum_apply _ hE]
  have hB : (z.packPositive b) (p ⁻¹' E) = ∑' j, b j E := by
    rw [← Measure.map_apply hp hE,z.packPositive_marginal hp _ (fun j => (simplexParts_ac hγ j).2),
      Measure.sum_apply _ hE]
  have ha := ENNReal.summable_toReal (hA ▸ measure_ne_top (z.packPositive a) (p ⁻¹' E))
  have hb := ENNReal.summable_toReal (hB ▸ measure_ne_top (z.packPositive b) (p ⁻¹' E))
  rw [VectorMeasure.map_apply _ hp hE]
  change ((z.packPositive a).toSignedMeasure - (z.packPositive b).toSignedMeasure) (p ⁻¹' E) = _
  rw [_root_.sub_apply,Measure.toSignedMeasure_apply_measurable (hp hE),
    Measure.toSignedMeasure_apply_measurable (hp hE),Measure.real,Measure.real,hA,hB,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),← ha.tsum_sub hb]
  exact tsum_congr (fun j => ((γ j).apply_eq_posPart_real_sub_negPart_real hE).symm)

#print axioms simplexSignedWeights_iff_L1
#print axioms PositiveSimplexNormalForm.packSignedVal_marginal_apply

def SimplexProbabilityWeights (μ : Measure X) (L : Set X) (Xj : ℕ → Set X)
    (γ : ℕ → Measure X) : Prop :=
  Measure.sum γ = μ.restrict L ∧ ∀ j, γ j ≪ μ.restrict (Xj j)

theorem simplexProbabilityWeights_finite {γ : ℕ → Measure X}
    (hγ : SimplexProbabilityWeights μ L Xj γ) (j : ℕ) : IsFiniteMeasure (γ j) :=
  isFiniteMeasure_of_le _ ((Measure.le_sum γ j).trans_eq hγ.1)

theorem PositiveSimplexNormalForm.probability_weights_exact
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L)
    [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (ν : Measure S) :
    (∃ y, (P y).restrict (p ⁻¹' L) = ν) ↔
      ∃ γ, SimplexProbabilityWeights μ L Xj γ ∧ z.packPositive γ = ν := by
  constructor
  · rintro ⟨y,rfl⟩
    let v := (P y).restrict (p ⁻¹' L)
    let γ := z.unpackPositive v
    have hvm : CountablyGeneratedAC P v :=
      (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    have hmap : v.map p = μ.restrict L := by
      change ((P y).restrict (p ⁻¹' L)).map p = _
      rw [← Measure.restrict_map hp hL,hP]
    have he := (z.packPositive_unpack hp v hvm).trans (supported_by_base_restriction hp hL hmap)
    have hγac (j : ℕ) := z.unpackPositive_ac hp hvm j
    let : ∀ j, IsFiniteMeasure (γ j) := fun j => by unfold γ PositiveSimplexNormalForm.unpackPositive v; infer_instance
    exact ⟨γ,⟨(z.packPositive_marginal hp γ hγac).symm.trans
      ((congrArg (Measure.map p) he).trans hmap),hγac⟩,he⟩
  · rintro ⟨γ,hγ,rfl⟩
    let : ∀ j, IsFiniteMeasure (γ j) := simplexProbabilityWeights_finite hγ
    let v := z.packPositive γ
    have hvm : v.map p = μ.restrict L := (z.packPositive_marginal hp γ hγ.2).trans hγ.1
    let : IsFiniteMeasure v := measure_solidHull_finite hp (hvm.le.trans Measure.restrict_le_self)
    obtain ⟨hP',hv⟩ := (z.generatedBand_iff hp hL hXj v).mp (z.packPositive_generated γ)
    have hs := hP'.restrict_family (hp hL)
    rw [hv] at hs
    exact generatedComplete_restrictBase P hp μ hP hFull hL v hs hvm

/-- The convex set of nonnegative coordinate laws. Testing midpoint
extremality is equivalent to testing all proper convex splits. -/
def SimplexProbabilityExtreme (μ : Measure X) (L : Set X) (Xj : ℕ → Set X)
    (γ : ℕ → Measure X) : Prop :=
  ∀ δ η, SimplexProbabilityWeights μ L Xj δ → SimplexProbabilityWeights μ L Xj η →
    (∀ j, δ j + η j = γ j + γ j) → δ = γ ∧ η = γ

omit [IsFiniteMeasure μ] in
private theorem simplexProbabilityExtreme_of_singular {γ : ℕ → Measure X}
    (hγ : SimplexProbabilityWeights μ L Xj γ)
    (hs : Pairwise (Function.onFun Measure.MutuallySingular γ)) :
    SimplexProbabilityExtreme μ L Xj γ := by
  classical
  intro δ η hδ hη hmid
  have hda (j : ℕ) : δ j ≪ γ j := by
    intro E hE
    have hEq := congrArg (fun r : Measure X => r E) (hmid j)
    simp only [Measure.add_apply,hE,add_zero,add_eq_zero] at hEq
    exact hEq.1
  have hea (j : ℕ) : η j ≪ γ j := by
    intro E hE
    have hEq := congrArg (fun r : Measure X => r E) (hmid j)
    simp only [Measure.add_apply,hE,add_zero,add_eq_zero] at hEq
    exact hEq.2
  have he (i : ℕ) : ∃ E : Set X, MeasurableSet E ∧ γ i Eᶜ = 0 ∧
      ∀ j, j ≠ i → γ j E = 0 := by
    let v (j : ℕ) := if j = i then 0 else γ j
    have hv : Measure.sum v ⟂ₘ γ i := by
      apply Measure.MutuallySingular.sum_left.mpr
      intro j
      by_cases h : j = i
      · simpa only [v,ite_eq_left h] using (Measure.MutuallySingular.zero_left : (0 : Measure X) ⟂ₘ γ i)
      · simpa only [v,ite_eq_right h] using hs h
    obtain ⟨E,hE,hvE,hγE⟩ := hv
    refine ⟨E,hE,hγE,fun j hj => ?_⟩
    have : v j E = 0 := nonpos_iff_eq_zero.mp (((Measure.le_sum v j) E).trans_eq hvE)
    simpa only [v,ite_eq_right hj] using this
  have hz (θ : ℕ → Measure X) (hθ : SimplexProbabilityWeights μ L Xj θ)
      (ha : ∀ j, θ j ≪ γ j) : θ = γ := by
    funext i
    obtain ⟨E,hE,hγi,hγrest⟩ := he i
    have hEval (w : ℕ → Measure X) (hW : ∀ j, w j ≪ γ j) :
        (Measure.sum w).restrict E = w i := by
      rw [Measure.restrict_sum _ hE]
      ext1 B hB
      rw [Measure.sum_apply _ hB,tsum_eq_single i]
      · rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hW i hγi))]
      · intro j hj
        rw [Measure.restrict_zero_set (hW j (hγrest j hj)),Measure.coe_zero,Pi.zero_apply]
    exact (hEval θ ha).symm.trans
      ((congrArg (fun q : Measure X => q.restrict E) (hθ.1.trans hγ.1.symm)).trans
        (hEval γ (fun _ => Measure.AbsolutelyContinuous.rfl)))
  exact ⟨hz δ hδ hda,hz η hη hea⟩

/-- A genuine common submeasure of two labels gives a nontrivial
midpoint split, by transferring it in opposite directions. -/
private theorem simplexProbabilityExtreme_singular {γ : ℕ → Measure X}
    (hγ : SimplexProbabilityWeights μ L Xj γ)
    (hE : SimplexProbabilityExtreme μ L Xj γ) :
    Pairwise (Function.onFun Measure.MutuallySingular γ) := by
  classical
  intro i j hij
  by_contra hn
  let a := γ i ⊓ γ j
  have ha : a ≠ 0 := by
    intro h
    exact hn (Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr h))
  let s (k l : ℕ) : Measure X := if l = k then a else 0
  let b (k : ℕ) : Measure X := if k = i ∨ k = j then γ k - a else γ k
  have haLe (k : ℕ) (h : k=i ∨ k=j) : a ≤ γ k := by
    rcases h with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  let : IsFiniteMeasure (γ i) := simplexProbabilityWeights_finite hγ i
  let : IsFiniteMeasure a := isFiniteMeasure_of_le (γ i) inf_le_left
  have hb (k : ℕ) : b k ≤ γ k := by
    by_cases hk : k=i ∨ k=j
    · simp only [b,ite_eq_left hk]
      exact fun E => Measure.sub_le E
    · simp only [b,ite_eq_right hk,le_rfl]
  have hSplit (k : ℕ) : b k + s i k + s j k = γ k := by
    by_cases hi : k=i
    · subst k
      simp only [s,b,ite_eq_left rfl, true_or,ite_true,ite_eq_right hij,add_zero]
      exact Measure.sub_add_cancel_of_le inf_le_left
    · by_cases hj : k=j
      · subst k
        simp only [s,b,ite_eq_right hij.symm,ite_eq_left rfl,or_true,ite_true,add_zero]
        exact Measure.sub_add_cancel_of_le inf_le_right
      · simp only [s,b,ite_eq_right hi,ite_eq_right hj,add_zero,ite_eq_right (not_or.mpr ⟨hi,hj⟩)]
  have hsSum (k : ℕ) : Measure.sum (s k) = a := by
    ext1 E hE
    rw [Measure.sum_apply _ hE,tsum_eq_single k]
    · simp only [s,ite_eq_left rfl]
    · intro l hl
      simp only [s,ite_eq_right hl,Measure.coe_zero,Pi.zero_apply]
  have hS (k : ℕ) (hk : k=i ∨ k=j) (l : ℕ) : s k l ≪ μ.restrict (Xj l) := by
    by_cases hl : l=k
    · subst l
      simp only [s,ite_eq_left rfl]
      exact (haLe k hk).absolutelyContinuous.trans (hγ.2 k)
    · simp only [s,ite_eq_right hl]
      exact Measure.AbsolutelyContinuous.zero _
  let δ (k : ℕ) := b k + s i k + s i k
  let η (k : ℕ) := b k + s j k + s j k
  have hsbase : Measure.sum b + a + a = μ.restrict L := by
    calc
      Measure.sum b + a + a = Measure.sum b + Measure.sum (s i) + Measure.sum (s j) := by simp only [hsSum]
      _ = Measure.sum (fun k => b k + s i k + s j k) := by simp only [Measure.sum_add_sum]
      _ = μ.restrict L := (congrArg Measure.sum (funext hSplit)).trans hγ.1
  have hδ : SimplexProbabilityWeights μ L Xj δ := by
    refine ⟨?_,fun k => ?_⟩
    · rw [show Measure.sum δ = Measure.sum b + Measure.sum (s i) + Measure.sum (s i) by
        simp only [Measure.sum_add_sum]; rfl,hsSum]
      exact hsbase
    · exact (((hb k).absolutelyContinuous.trans (hγ.2 k)).add_left (hS i (Or.inl rfl) k)).add_left
        (hS i (Or.inl rfl) k)
  have hη : SimplexProbabilityWeights μ L Xj η := by
    refine ⟨?_,fun k => ?_⟩
    · rw [show Measure.sum η = Measure.sum b + Measure.sum (s j) + Measure.sum (s j) by
        simp only [Measure.sum_add_sum]; rfl,hsSum]
      exact hsbase
    · exact (((hb k).absolutelyContinuous.trans (hγ.2 k)).add_left (hS j (Or.inr rfl) k)).add_left
        (hS j (Or.inr rfl) k)
  have hmid (k : ℕ) : δ k + η k = γ k + γ k := by
    rw [← hSplit k]
    change (b k + s i k + s i k) + (b k + s j k + s j k) =
      (b k + s i k + s j k) + (b k + s i k + s j k)
    abel
  have hg := congrFun (hE δ η hδ hη hmid).1 i
  have hd : δ i = γ i + a := by
    change b i + s i i + s i i = _
    simp only [s,ite_eq_left rfl]
    have h := hSplit i
    simp only [s,ite_eq_left rfl,ite_eq_right hij,add_zero] at h
    rw [h]
  rw [hd] at hg
  have h0 : (γ i + a) univ = γ i univ := congrArg (fun v : Measure X => v univ) hg
  rw [Measure.add_apply] at h0
  have hz : a univ = 0 := (ENNReal.add_right_inj (measure_ne_top (γ i) univ)).mp (by simpa only [add_zero] using h0)
  exact ha (Measure.measure_univ_eq_zero.mp hz)

theorem simplexProbabilityExtreme_iff_singular {γ : ℕ → Measure X}
    (hγ : SimplexProbabilityWeights μ L Xj γ) :
    SimplexProbabilityExtreme μ L Xj γ ↔ Pairwise (Function.onFun Measure.MutuallySingular γ) :=
  ⟨simplexProbabilityExtreme_singular hγ,simplexProbabilityExtreme_of_singular hγ⟩

#print axioms PositiveSimplexNormalForm.probability_weights_exact
#print axioms simplexProbabilityExtreme_iff_singular

omit [IsFiniteMeasure μ] in
/-- The singular labels are exactly one-row choices on a measurable
partition modulo the restricted base law. -/
theorem simplexProbability_singular_iff_selector {γ : ℕ → Measure X}
    (hγ : SimplexProbabilityWeights μ L Xj γ) :
    Pairwise (Function.onFun Measure.MutuallySingular γ) ↔
      ∃ E : ℕ → Set X, (∀ j, MeasurableSet (E j)) ∧
        Pairwise (fun i j => μ.restrict L (E i ∩ E j) = 0) ∧
        μ.restrict L (⋃ j, E j)ᶜ = 0 ∧
        ∀ j, γ j = (μ.restrict L).restrict (E j) := by
  classical
  constructor
  · intro hs
    have he (i : ℕ) : ∃ E : Set X, MeasurableSet E ∧ γ i Eᶜ = 0 ∧
        ∀ j, j ≠ i → γ j E = 0 := by
      let v (j : ℕ) := if j = i then 0 else γ j
      have hv : Measure.sum v ⟂ₘ γ i := by
        apply Measure.MutuallySingular.sum_left.mpr
        intro j
        by_cases h : j = i
        · simpa only [v,ite_eq_left h] using
            (Measure.MutuallySingular.zero_left : (0 : Measure X) ⟂ₘ γ i)
        · simpa only [v,ite_eq_right h] using hs h
      obtain ⟨E,hE,hvE,hγE⟩ := hv
      refine ⟨E,hE,hγE,fun j hj => ?_⟩
      have : v j E = 0 := nonpos_iff_eq_zero.mp (((Measure.le_sum v j) E).trans_eq hvE)
      simpa only [v,ite_eq_right hj] using this
    choose E hE hsupp hrest using he
    have hEq (i : ℕ) : γ i = (μ.restrict L).restrict (E i) := by
      rw [← hγ.1,Measure.restrict_sum _ (hE i)]
      ext1 B hB
      rw [Measure.sum_apply _ hB,tsum_eq_single i]
      · rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hsupp i))]
      · intro j hj
        rw [Measure.restrict_zero_set (hrest i j hj),Measure.coe_zero,Pi.zero_apply]
    refine ⟨E,hE,?_ ,?_ ,hEq⟩
    · intro i j h
      have hh := congrArg (fun ν : Measure X => ν (E j)) (hEq i)
      rw [Measure.restrict_apply (hE j),inter_comm] at hh
      exact hh.symm.trans (hrest j i h)
    · rw [← hγ.1,Measure.sum_apply _ (MeasurableSet.iUnion hE).compl]
      exact ENNReal.tsum_eq_zero.mpr (fun j =>
        measure_mono_null (compl_subset_compl.mpr (subset_iUnion E j)) (hsupp j))
  · rintro ⟨E,hE,hd,hcov,hEq⟩ i j hij
    refine ⟨(E i)ᶜ,(hE i).compl,?_ ,?_⟩
    · rw [hEq i,Measure.restrict_apply (hE i).compl,compl_inter_self,measure_empty]
    · rw [compl_compl,hEq j,Measure.restrict_apply (hE i)]
      exact hd hij

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackPositive_add (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (ν η : Measure S) (i : ℕ) :
    z.unpackPositive (ν+η) i = z.unpackPositive ν i + z.unpackPositive η i := by
  rw [unpackPositive,Measure.restrict_add,Measure.map_add _ _ hp]
  rfl

theorem PositiveSimplexNormalForm.packPositive_add (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (γ δ : ℕ → Measure X)
    [∀ j, IsFiniteMeasure (γ j)] [∀ j, IsFiniteMeasure (δ j)] :
    z.packPositive (fun j => γ j + δ j) = z.packPositive γ + z.packPositive δ := by
  rw [packPositive,packPositive,packPositive,Measure.sum_add_sum]
  exact congrArg Measure.sum (funext (fun j => baseDensityRow_add hp (z.marginal j) _ _))

/-- Exact vertex statement transported to the physical fixed-marginal
family on the finite-rank patch. -/
theorem PositiveSimplexNormalForm.probability_vertex_selector
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L)
    [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (γ : ℕ → Measure X) (hγ : SimplexProbabilityWeights μ L Xj γ) :
    (∀ a b : Y, (P a).restrict (p ⁻¹' L) + (P b).restrict (p ⁻¹' L) =
      z.packPositive γ + z.packPositive γ →
      (P a).restrict (p ⁻¹' L) = z.packPositive γ ∧ (P b).restrict (p ⁻¹' L) = z.packPositive γ) ↔
      ∃ E : ℕ → Set X, (∀ j, MeasurableSet (E j)) ∧
        Pairwise (fun i j => μ.restrict L (E i ∩ E j) = 0) ∧
        μ.restrict L (⋃ j, E j)ᶜ = 0 ∧
        ∀ j, γ j = (μ.restrict L).restrict (E j) := by
  rw [← simplexProbability_singular_iff_selector hγ,← simplexProbabilityExtreme_iff_singular hγ]
  let : ∀ i, IsFiniteMeasure (γ i) := simplexProbabilityWeights_finite hγ
  have her := z.probability_weights_exact hp hL hXj hP hFull
  constructor
  · intro h δ η hδ hη hsplit
    let : ∀ i, IsFiniteMeasure (δ i) := simplexProbabilityWeights_finite hδ
    let : ∀ i, IsFiniteMeasure (η i) := simplexProbabilityWeights_finite hη
    obtain ⟨a,ha⟩ := (her (z.packPositive δ)).mpr ⟨δ,hδ,rfl⟩
    obtain ⟨b,hb⟩ := (her (z.packPositive η)).mpr ⟨η,hη,rfl⟩
    have hh : (P a).restrict (p ⁻¹' L) + (P b).restrict (p ⁻¹' L) =
        z.packPositive γ + z.packPositive γ := by
      rw [ha,hb,← z.packPositive_add hp, ← z.packPositive_add hp,funext hsplit]
    obtain ⟨ha',hb'⟩ := h a b hh
    constructor
    · funext i
      have he := congrArg (fun v => z.unpackPositive v i) (ha.symm.trans ha')
      simpa only [z.unpackPositive_pack hp δ hδ.2,z.unpackPositive_pack hp γ hγ.2] using he
    · funext i
      have he := congrArg (fun v => z.unpackPositive v i) (hb.symm.trans hb')
      simpa only [z.unpackPositive_pack hp η hη.2,z.unpackPositive_pack hp γ hγ.2] using he
  · intro h a b hsplit
    obtain ⟨δ,hδ,ha⟩ := (her ((P a).restrict (p ⁻¹' L))).mp ⟨a,rfl⟩
    obtain ⟨η,hη,hb⟩ := (her ((P b).restrict (p ⁻¹' L))).mp ⟨b,rfl⟩
    let : ∀ i, IsFiniteMeasure (δ i) := simplexProbabilityWeights_finite hδ
    let : ∀ i, IsFiniteMeasure (η i) := simplexProbabilityWeights_finite hη
    have hh (i : ℕ) : δ i + η i = γ i + γ i := by
      have he := congrArg (fun v => z.unpackPositive v i) hsplit
      rw [← ha,← hb] at he
      simpa only [z.unpackPositive_add hp,z.unpackPositive_pack hp δ hδ.2,
        z.unpackPositive_pack hp η hη.2,z.unpackPositive_pack hp γ hγ.2] using he
    obtain ⟨hδ',hη'⟩ := h δ η hδ hη hh
    exact ⟨ha.symm.trans (congrArg z.packPositive hδ'),hb.symm.trans (congrArg z.packPositive hη')⟩

#print axioms simplexProbability_singular_iff_selector
#print axioms PositiveSimplexNormalForm.probability_vertex_selector

omit [IsFiniteMeasure μ] in
theorem simplexProbability_unique_with_selector
    {γ δ : ℕ → Measure X} (hδ : SimplexProbabilityWeights μ L Xj δ)
    {E : ℕ → Set X} (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (fun i j => μ.restrict L (E i ∩ E j) = 0))
    (hγ : ∀ i, γ i = (μ.restrict L).restrict (E i))
    (h : ∀ i, δ i ≪ γ i) : δ = γ := by
  classical
  funext i
  have hδi : (δ i).restrict (E i) = δ i := by
    apply Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (h i ?_))
    change γ i (E i)ᶜ = 0
    rw [hγ i,Measure.restrict_apply (hE i).compl,compl_inter_self,measure_empty]
  have hRest (j : ℕ) (hj : j ≠ i) : (δ j).restrict (E i) = 0 := by
    apply Measure.restrict_zero_set (h j ?_)
    rw [hγ j,Measure.restrict_apply (hE i)]
    exact hd hj.symm
  rw [hγ i,← hδ.1,Measure.restrict_sum _ (hE i)]
  ext1 B hB
  rw [Measure.sum_apply _ hB,tsum_eq_single i]
  · rw [hδi]
  · intro j hj
    rw [hRest j hj,Measure.coe_zero,Pi.zero_apply]

omit [IsFiniteMeasure μ] in
theorem PositiveSimplexNormalForm.unpackPositive_smul
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (c : ℝ≥0∞) (ν : Measure S) (j : ℕ) :
    z.unpackPositive (c • ν) j = c • z.unpackPositive ν j := by
  rw [unpackPositive,Measure.restrict_smul,Measure.map_smul _ hp.aemeasurable]
  rfl

/-- Affine extreme points, not just the equivalent midpoint test. -/
theorem PositiveSimplexNormalForm.probability_affine_vertex_selector
    (z : PositiveSimplexNormalForm P p μ L Xj)
    (hp : Measurable p) (hL : MeasurableSet L) (hXj : ∀ j, Xj j ⊆ L)
    [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (γ : ℕ → Measure X) (hγ : SimplexProbabilityWeights μ L Xj γ) :
    (∀ (a b : Y) (c d : ℝ≥0∞), c ≠ 0 → d ≠ 0 → c+d=1 →
      c • (P a).restrict (p ⁻¹' L) + d • (P b).restrict (p ⁻¹' L) = z.packPositive γ →
      (P a).restrict (p ⁻¹' L) = z.packPositive γ ∧ (P b).restrict (p ⁻¹' L) = z.packPositive γ) ↔
      ∃ E : ℕ → Set X, (∀ j, MeasurableSet (E j)) ∧
        Pairwise (fun i j => μ.restrict L (E i ∩ E j) = 0) ∧
        μ.restrict L (⋃ j, E j)ᶜ = 0 ∧
        ∀ j, γ j = (μ.restrict L).restrict (E j) := by
  let : ∀ i, IsFiniteMeasure (γ i) := simplexProbabilityWeights_finite hγ
  constructor
  · intro h
    apply (z.probability_vertex_selector hp hL hXj hP hFull γ hγ).mp
    intro a b hab
    let c : ℝ≥0∞ := 1/2
    have hc : c ≠ 0 := (ENNReal.half_pos one_ne_zero).ne'
    have hs : c+c=1 := ENNReal.add_halves 1
    apply h a b c c hc hc hs
    rw [← smul_add,hab,smul_add,← add_smul,hs,one_smul]
  · rintro ⟨E,hE,hd,hcov,hγE⟩ a b c d hc hd' hcd he
    have her := z.probability_weights_exact hp hL hXj hP hFull
    obtain ⟨δ,hδ,ha⟩ := (her ((P a).restrict (p ⁻¹' L))).mp ⟨a,rfl⟩
    obtain ⟨η,hη,hb⟩ := (her ((P b).restrict (p ⁻¹' L))).mp ⟨b,rfl⟩
    let : ∀ i, IsFiniteMeasure (δ i) := simplexProbabilityWeights_finite hδ
    let : ∀ i, IsFiniteMeasure (η i) := simplexProbabilityWeights_finite hη
    have hco (i : ℕ) : c • δ i + d • η i = γ i := by
      have h := congrArg (fun q : Measure S => z.unpackPositive q i) he
      rw [← ha,← hb] at h
      simpa only [z.unpackPositive_add hp,z.unpackPositive_smul hp,
        z.unpackPositive_pack hp δ hδ.2,z.unpackPositive_pack hp η hη.2,z.unpackPositive_pack hp γ hγ.2] using h
    have hac (i : ℕ) : δ i ≪ γ i ∧ η i ≪ γ i := by
      constructor
      · intro U hU
        have h := congrArg (fun q : Measure X => q U) (hco i)
        simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,hU,add_eq_zero] at h
        exact (mul_eq_zero.mp h.1).resolve_left hc
      · intro U hU
        have h := congrArg (fun q : Measure X => q U) (hco i)
        simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,hU,add_eq_zero] at h
        exact (mul_eq_zero.mp h.2).resolve_left hd'
    have hδγ := simplexProbability_unique_with_selector hδ hE hd hγE (fun i => (hac i).1)
    have hηγ := simplexProbability_unique_with_selector hη hE hd hγE (fun i => (hac i).2)
    exact ⟨ha.symm.trans (congrArg z.packPositive hδγ),hb.symm.trans (congrArg z.packPositive hηγ)⟩

/-- The rank construction and the actual signed linear/order normal
form of Theorem 11.1.2. The mass equality is literal total variation. -/
theorem finiteSimplex_signed (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      let L := ⋃ n, R n \ R (n+1)
      let Xj (j : ℕ) := L ∩ R (j+1)
      ∃ z : PositiveSimplexNormalForm P p μ L Xj,
        ∃ e : signedGeneratedBand z.row ≃ₗ[ℝ] z.signedWeightSubmodule hp,
          (∀ a b, (e a).1 ≤ (e b).1 ↔ a.1 ≤ b.1) ∧
          ∀ γ, (e.symm γ).1.totalVariation univ = ∑' j, (γ.1 j).totalVariation univ := by
  obtain ⟨R,hanti,hR,z⟩ := finiteSimplex_positive P hp μ hP hFull
  let L := ⋃ n, R n \ R (n+1)
  have hL : MeasurableSet L :=
    MeasurableSet.iUnion (fun n => (hR n).1.diff (hR (n+1)).1)
  refine ⟨R,hanti,hR,?_⟩
  obtain ⟨z⟩ := z
  let e := z.signedRowLinearEquiv hp hL (fun _ => inter_subset_left)
  refine ⟨z,e,z.signedRowLinearEquiv_order hp hL (fun _ => inter_subset_left),fun γ => ?_⟩
  exact z.packSignedVal_mass hp γ.1 γ.2

#print axioms PositiveSimplexNormalForm.probability_affine_vertex_selector
#print axioms finiteSimplex_signed

/-- The positive measure-coordinate slice is exactly the probability
vectors of measurable nonnegative densities, zero-extended per row. -/
theorem simplexProbabilityWeights_iff_density
    {γ : ℕ → Measure X} (hXj : ∀ j, MeasurableSet (Xj j)) (hSub : ∀ j, Xj j ⊆ L) :
    SimplexProbabilityWeights μ L Xj γ ↔
      ∃ f : ℕ → X → ℝ≥0∞, (∀ j, Measurable (f j)) ∧
        (∀ j, γ j = (μ.restrict L).withDensity (f j)) ∧
        (∀ j, f j =ᵐ[(μ.restrict L).restrict (Xj j)ᶜ] 0) ∧
        (∑' j, f j) =ᵐ[μ.restrict L] (1 : X → ℝ≥0∞) := by
  let m := μ.restrict L
  have h1 : Measurable (1 : X → ℝ≥0∞) := measurable_const
  have hb (f : ℕ → X → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
      Measure.sum (fun j => m.withDensity (f j)) = m ↔
        (∑' j, f j) =ᵐ[m] (1 : X → ℝ≥0∞) := by
    rw [← withDensity_tsum hf]
    have ht : Measurable (∑' j, f j) := by
      have he : (∑' j, f j) = fun x => ∑' j, f j x := by
        funext x
        exact Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
      rw [he]
      set_option linter.deprecated false in
      exact Measurable.ennreal_tsum hf
    simpa only [withDensity_one] using
      (withDensity_eq_iff_of_sigmaFinite (μ := m) ht.aemeasurable h1.aemeasurable)
  constructor
  · intro h
    let f (j : ℕ) := (γ j).rnDeriv m
    have hf (j : ℕ) : Measurable (f j) := Measure.measurable_rnDeriv _ _
    have hγle (j : ℕ) : γ j ≤ m := (Measure.le_sum γ j).trans_eq h.1
    have hfe (j : ℕ) : m.withDensity (f j) = γ j := by
      let : IsFiniteMeasure (γ j) := simplexProbabilityWeights_finite h j
      exact Measure.withDensity_rnDeriv_eq _ _ (hγle j).absolutelyContinuous
    refine ⟨f,hf,fun j => (hfe j).symm,?_,(hb f hf).mp ?_⟩
    · intro j
      have h0 : γ j (Xj j)ᶜ = 0 := h.2 j (by
        rw [Measure.restrict_apply (hXj j).compl,compl_inter_self,measure_empty])
      rw [← hfe j,withDensity_apply _ (hXj j).compl,lintegral_eq_zero_iff (hf j)] at h0
      exact h0
    · simpa only [hfe] using h.1
  · rintro ⟨f,hf,hγ,h0,hs⟩
    have hsum := (hb f hf).mpr hs
    have he : Measure.sum γ = m := (congrArg Measure.sum (funext hγ)).trans hsum
    refine ⟨he,fun j => ?_⟩
    have hj : γ j ≤ m := (Measure.le_sum γ j).trans_eq he
    have hnull : γ j (Xj j)ᶜ = 0 := by
      rw [hγ j,withDensity_apply _ (hXj j).compl,lintegral_eq_zero_iff (hf j)]
      exact h0 j
    have hr : (γ j).restrict (Xj j) = γ j :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
    have hx : m.restrict (Xj j) = μ.restrict (Xj j) := by
      rw [show m = μ.restrict L from rfl,Measure.restrict_restrict (hXj j),
        inter_eq_left.mpr (hSub j)]
    rw [← hx]
    exact (hr.symm.trans_le (Measure.restrict_mono_measure hj _)).absolutelyContinuous

#print axioms simplexProbabilityWeights_iff_density

end InvariantsAndUniversality.MeasureGeometry
