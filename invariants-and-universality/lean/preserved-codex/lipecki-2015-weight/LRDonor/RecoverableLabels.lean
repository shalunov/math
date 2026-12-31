module

public import LRDonor.FiniteSimplex
import Mathlib.MeasureTheory.VectorMeasure.Order

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 900000

def RankCells (T : Set S) : Set (Set S) :=
  {C | MeasurableSet C ∧ C ⊆ T}

def EventInfiniteRank (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (T : Set S) (U : Set X) : Prop :=
  ∀ B ⊆ U, MeasurableSet B → 0 < μ B → ∀ n : ℕ, RankObservedOn P p μ (RankCells T) B n

theorem EventInfiniteRank.localize {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {T : Set S} {U V : Set X} (h : EventInfiniteRank P p μ T U) (hle : V ⊆ U) :
    EventInfiniteRank P p μ T V :=
  fun B hB => h B (hB.trans hle)

theorem EventInfiniteRank.mono {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {T T' : Set S} {U : Set X} (h : EventInfiniteRank P p μ T U) (hle : T ⊆ T') :
    EventInfiniteRank P p μ T' U :=
  fun B hB hm hp n => (h B hB hm hp n).mono (fun _ hC => ⟨hC.1,hC.2.trans hle⟩)

theorem rankObservedOn_base_mono {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : Set (Set S)} {B E : Set X} {n : ℕ}
    (h : RankObservedOn P p μ A B n) (hle : B ⊆ E) :
    RankObservedOn P p μ A E n := by
  obtain ⟨D,hD,hDm,hDp,C,hC,hcd,hρ⟩ := h
  exact ⟨D,hD.trans hle,hDm,hDp,C,hC,hcd,hρ⟩

private theorem positive_chooseSide (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (hpos : 0 < μ B) {n : ℕ} (A E : Fin n → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ i, ∀ᵐ x ∂μ, x ∈ B → x ∈ A i ∨ x ∈ E i) :
    ∃ D ⊆ B, MeasurableSet D ∧ 0 < μ D ∧ ∃ J : Finset (Fin n),
      (∀ i ∈ J, D ⊆ A i) ∧ (∀ i ∉ J, D ⊆ E i) := by
  classical
  let V (J : Finset (Fin n)) := B ∩ (⋂ i : {i // i ∈ J}, A i) ∩ (⋂ i : {i // i ∉ J}, E i)
  have hV (J : Finset (Fin n)) : MeasurableSet (V J) :=
    (hB.inter (MeasurableSet.iInter (fun i : {i // i ∈ J} => hA i.1))).inter (MeasurableSet.iInter (fun i : {i // i ∉ J} => hE i.1))
  have ha : ∀ᵐ x ∂μ, x ∈ B → x ∈ ⋃ J, V J := by
    filter_upwards [ae_all_iff.mpr hcov] with x hx hxB
    let J : Finset (Fin n) := Finset.univ.filter (fun i => x ∈ A i)
    have hm (i : Fin n) : i ∈ J ↔ x ∈ A i := by simp [J]
    apply mem_iUnion.mpr
    exact ⟨J,⟨⟨hxB,mem_iInter.mpr (fun i => (hm i).mp i.2)⟩,
      mem_iInter.mpr (fun i => (hx i hxB).resolve_left (fun h => i.2 ((hm i).mpr h)))⟩⟩
  have hd : ∃ J, 0 < μ (V J) := by
    by_contra hn
    have hu : μ (⋃ J, V J) = 0 := measure_iUnion_null (fun J => nonpos_iff_eq_zero.mp
      (le_of_not_gt (fun h => hn ⟨J,h⟩)))
    exact hpos.ne' (nonpos_iff_eq_zero.mp (by simpa only [hu] using measure_mono_ae ha))
  obtain ⟨J,hJ⟩ := hd
  exact ⟨V J,fun _ h => h.1.1,hV J,hJ,J,
    fun i hi x hx => mem_iInter.mp hx.1.2 ⟨i,hi⟩,
    fun i hi x hx => mem_iInter.mp hx.2 ⟨i,hi⟩⟩

theorem rankObservedOn_union_bound
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {T U : Set S} (hT : MeasurableSet T) (hU : MeasurableSet U)
    {B : Set X} (m n : ℕ) (h : RankObservedOn P p μ (RankCells (T ∪ U)) B (m+n)) :
    RankObservedOn P p μ (RankCells T) B m ∨ RankObservedOn P p μ (RankCells U) B n := by
  classical
  obtain ⟨D,hDB,hD,hpos,C,hC,hcd,hρ⟩ := h
  let C₁ (i : Fin (m+n)) := C i ∩ T
  let C₂ (i : Fin (m+n)) := C i ∩ U
  have hC₁ (i) : MeasurableSet (C₁ i) := (hC i).1.inter hT
  have hC₂ (i) : MeasurableSet (C₂ i) := (hC i).1.inter hU
  choose A hA using fun i => conditionalAvailability_exists P hp μ hP (hC₁ i)
  choose E hE using fun i => conditionalAvailability_exists P hp μ hP (hC₂ i)
  have hcov (i : Fin (m+n)) : ∀ᵐ x ∂μ, x ∈ D → x ∈ A i ∨ x ∈ E i := by
    obtain ⟨ρ,hρ,hz⟩ := hρ i
    have hres := supported_by_base_restriction hp hD hρ.2
    have hg := hρ.1.restrict_family (hp hD)
    rw [hres] at hg
    let : IsFiniteMeasure ρ := measure_solidHull_finite hp (hρ.2.le.trans Measure.restrict_le_self)
    obtain ⟨y,hy⟩ := generatedComplete_restrictBase P hp μ hP hFull hD ρ hg hρ.2
    have hdom : ρ ≤ P y := hy.symm.trans_le Measure.restrict_le_self
    let F := (A i ∪ E i)ᶜ
    have hF : MeasurableSet F := ((hA i).measurable.union (hE i).measurable).compl
    have hleft : ρ ((p ⁻¹' F) ∩ C₁ i) = 0 := by
      rw [← Measure.restrict_apply (hp hF),← Measure.map_apply hp hF]
      apply nonpos_iff_eq_zero.mp
      refine le_trans (Measure.map_mono (Measure.restrict_mono_measure hdom _) hp F)
        (le_trans ((hA i).upper y F) ?_)
      have heq : F ∩ A i = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr (fun _ hx ha => hx (Or.inl ha)))
      rw [Measure.restrict_apply hF,heq,measure_empty]
    have hright : ρ ((p ⁻¹' F) ∩ C₂ i) = 0 := by
      rw [← Measure.restrict_apply (hp hF),← Measure.map_apply hp hF]
      apply nonpos_iff_eq_zero.mp
      refine le_trans (Measure.map_mono (Measure.restrict_mono_measure hdom _) hp F)
        (le_trans ((hE i).upper y F) ?_)
      have heq : F ∩ E i = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr (fun _ hx ha => hx (Or.inr ha)))
      rw [Measure.restrict_apply hF,heq,measure_empty]
    have hsub : p ⁻¹' F ⊆ ((p ⁻¹' F) ∩ C₁ i) ∪ ((p ⁻¹' F) ∩ C₂ i) ∪ (C i)ᶜ := by
      intro x hx
      by_cases hc : x ∈ C i
      · exact Or.inl (((hC i).2 hc).imp (fun h => ⟨hx,hc,h⟩) (fun h => ⟨hx,hc,h⟩))
      · exact Or.inr hc
    have hz' : ρ (p ⁻¹' F) = 0 := measure_mono_null hsub
      (measure_union_null (measure_union_null hleft hright) hz)
    rw [← Measure.map_apply hp hF,hρ.2,Measure.restrict_apply hF] at hz'
    apply ae_iff.mpr
    have heq : {x | ¬(x ∈ D → x ∈ A i ∨ x ∈ E i)} = F ∩ D := by ext x; simp [F]; tauto
    rwa [heq]
  obtain ⟨F,hFD,hFm,hFp,J,hJ₁,hJ₂⟩ := positive_chooseSide μ hD hpos A E
    (fun i => (hA i).measurable) (fun i => (hE i).measurable) hcov
  have makeLeft (hcard : m ≤ J.card) : RankObservedOn P p μ (RankCells T) B m := by
    let f : Fin m ↪ J := Fin.castLEEmb hcard |>.trans J.equivFin.symm.toEmbedding
    let ψ (i : Fin m) : Fin (m+n) := (f i).1
    have hψ : Function.Injective ψ := fun i j h => f.injective (Subtype.ext h)
    refine ⟨F,hFD.trans hDB,hFm,hFp,C₁ ∘ ψ,
      fun i => ⟨hC₁ (ψ i),inter_subset_right⟩,?_,?_⟩
    · intro i j hn
      exact (hcd (fun h => hn (hψ h))).mono inter_subset_left inter_subset_left
    · intro i
      obtain ⟨r,hr,hz⟩ := (hA (ψ i)).realize
      exact ⟨_,(show SupportedBaseRow P p μ (A (ψ i)) (C₁ (ψ i)) r from ⟨hr,hz⟩).localize
        hp hFm (hJ₁ (ψ i) (f i).2)⟩
  by_cases hcard : m ≤ J.card
  · exact Or.inl (makeLeft hcard)
  · right
    have hsum : J.card + Jᶜ.card = m+n := by
      rw [Finset.card_compl,Fintype.card_fin,Nat.add_sub_of_le (by
        simpa only [Fintype.card_fin] using Finset.card_le_univ J)]
    have hn : n ≤ Jᶜ.card := by omega
    let Jc : Finset (Fin (m+n)) := Jᶜ
    let f : Fin n ↪ Jc := Fin.castLEEmb hn |>.trans Jc.equivFin.symm.toEmbedding
    let ψ (i : Fin n) : Fin (m+n) := (f i).1
    have hψ : Function.Injective ψ := fun i j h => f.injective (Subtype.ext h)
    refine ⟨F,hFD.trans hDB,hFm,hFp,C₂ ∘ ψ,
      fun i => ⟨hC₂ (ψ i),inter_subset_right⟩,?_,?_⟩
    · intro i j hn
      exact (hcd (fun h => hn (hψ h))).mono inter_subset_left inter_subset_left
    · intro i
      obtain ⟨r,hr,hz⟩ := (hE (ψ i)).realize
      exact ⟨_,(show SupportedBaseRow P p μ (E (ψ i)) (C₂ (ψ i)) r from ⟨hr,hz⟩).localize
        hp hFm (hJ₂ (ψ i) (Finset.mem_compl.mp (f i).2))⟩

theorem eventInfiniteLevel_exists
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) (T : Set S) :
    ∃ (R : ℕ → Set X),
      (∀ n, ObservationRankLevel P p μ (RankCells T) n (R n)) ∧
      ∀ U, MeasurableSet U → (EventInfiniteRank P p μ T U ↔ μ (U \ ⋂ n, R n) = 0) := by
  classical
  choose R hR using (fun n => observationRankLevel_exists P hp μ hP hFull
    (A := RankCells T) (fun _ h => h.1) n)
  refine ⟨R,hR,fun U hU => ⟨?_,?_⟩⟩
  · intro h
    have hzero (n) : μ (U \ R n) = 0 := by
      by_contra hn
      have hE := hU.diff (hR n).1
      have hr := h (U \ R n) sdiff_subset hE (bot_lt_iff_ne_bot.mpr hn) n
      have hh := ((hR n).2 _ hE).mpr hr
      have he : (U \ R n) ∩ R n = ∅ := by ext; simp
      rw [he,measure_empty] at hh
      exact (lt_irrefl _ hh)
    have he : U \ (⋂ n, R n) = ⋃ n, (U \ R n) := by
      ext x
      simp only [Set.mem_sdiff,mem_iInter,mem_iUnion,not_forall]
      constructor
      · rintro ⟨hx,n,hn⟩
        exact ⟨n,hx,hn⟩
      · rintro ⟨n,hx,hn⟩
        exact ⟨hx,n,hn⟩
    rw [he]
    exact measure_iUnion_null hzero
  · intro h B hBU hB hpos n
    have hsub : B \ R n ⊆ U \ (⋂ n, R n) := by
      intro x hx
      exact ⟨hBU hx.1,fun h => hx.2 (mem_iInter.mp h n)⟩
    have hzero : μ (B \ R n) = 0 := measure_mono_null hsub h
    apply ((hR n).2 B hB).mp
    by_contra hn
    have hzero' := measure_union_null (nonpos_iff_eq_zero.mp (le_of_not_gt hn)) hzero
    have hs : B ⊆ (B ∩ R n) ∪ (B \ R n) := by
      intro x hx
      by_cases h : x ∈ R n
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
    exact hpos.ne' (measure_mono_null hs hzero')

private theorem eventInfinite_union_cover
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {T V : Set S} (hT : MeasurableSet T) (hV : MeasurableSet V)
    {U : Set X} (hU : MeasurableSet U) (hinf : EventInfiniteRank P p μ (T ∪ V) U) :
    ∃ (A B : Set X), MeasurableSet A ∧ MeasurableSet B ∧
      μ (U \ (A ∪ B)) = 0 ∧ EventInfiniteRank P p μ T A ∧ EventInfiniteRank P p μ V B := by
  classical
  obtain ⟨R,hR,hr⟩ := eventInfiniteLevel_exists P hp μ hP hFull T
  obtain ⟨Q,hQ,hq⟩ := eventInfiniteLevel_exists P hp μ hP hFull V
  let A := ⋂ n, R n
  let B := ⋂ n, Q n
  have hA : MeasurableSet A := MeasurableSet.iInter (fun i => (hR i).1)
  have hB : MeasurableSet B := MeasurableSet.iInter (fun i => (hQ i).1)
  refine ⟨A,B,hA,hB,?_,(hr A hA).mpr (by simp [A]),(hq B hB).mpr (by simp [B])⟩
  have he : U \ (A ∪ B) = ⋃ i : ℕ × ℕ, (U \ (R i.1 ∪ Q i.2)) := by
    ext x
    simp only [A,B,Set.mem_sdiff,mem_union,mem_iUnion,mem_iInter,not_or,not_forall]
    constructor
    · rintro ⟨hU,⟨m,hm⟩,n,hn⟩
      exact ⟨(m,n),hU,hm,hn⟩
    · rintro ⟨⟨m,n⟩,hU,hm,hn⟩
      exact ⟨hU,⟨m,hm⟩,n,hn⟩
  rw [he]
  apply measure_iUnion_null
  rintro ⟨m,n⟩
  let F := U \ (R m ∪ Q n)
  have hF : MeasurableSet F := hU.diff ((hR m).1.union (hQ n).1)
  by_contra hn
  have hh := hinf F sdiff_subset hF (bot_lt_iff_ne_bot.mpr hn) (m+n)
  rcases rankObservedOn_union_bound P hp μ hP hFull hT hV m n hh with ha | hb
  · have he : F ∩ R m = ∅ := by ext x; simp [F]; tauto
    have hh := ((hR m).2 F hF).mpr ha
    rw [he,measure_empty] at hh
    exact (lt_irrefl _ hh)
  · have he : F ∩ Q n = ∅ := by ext x; simp [F]
    have hh := ((hQ n).2 F hF).mpr hb
    rw [he,measure_empty] at hh
    exact (lt_irrefl _ hh)

private theorem rankObservedOn_localize_cells
    {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {T : Set S} {U A : Set X} {n : ℕ} (hp : Measurable p)
    (hA : MeasurableSet A) (hle : U ⊆ A) (h : RankObservedOn P p μ (RankCells T) U n) :
    RankObservedOn P p μ (RankCells (T ∩ p ⁻¹' A)) U n := by
  obtain ⟨B,hBU,hB,hpos,C,hC,hcd,hρ⟩ := h
  refine ⟨B,hBU,hB,hpos,fun i => C i ∩ p ⁻¹' A,
    fun i => ⟨(hC i).1.inter (hp hA),inter_subset_inter_left _ (hC i).2⟩,
    fun i j hij => (hcd hij).mono inter_subset_left inter_subset_left,?_⟩
  intro i
  obtain ⟨r,hr,hz⟩ := hρ i
  have hsub : p ⁻¹' Aᶜ ⊆ p ⁻¹' Bᶜ := fun x hx h => hx (hle (hBU h))
  have hz' : r (p ⁻¹' Aᶜ) = 0 := measure_mono_null hsub (by
    rw [← Measure.map_apply hp hB.compl,hr.2,Measure.restrict_apply hB.compl,compl_inter_self,measure_empty])
  refine ⟨r,hr,?_⟩
  rw [compl_inter,← preimage_compl]
  exact measure_union_null hz hz'

structure InfiniteRankCut (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (T : Set S) (U : Set X) where
  patch : Set X
  patch_sub : patch ⊆ U
  patch_measurable : MeasurableSet patch
  cell : Set S
  cell_sub : cell ⊆ T
  cell_measurable : MeasurableSet cell
  row : Measure S
  supported : SupportedBaseRow P p μ patch cell row
  residual : EventInfiniteRank P p μ (T \ cell) patch

private theorem infiniteRankCut_local
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {T : Set S} (hT : MeasurableSet T) {U : Set X} (hU : MeasurableSet U) (hpos : 0 < μ U)
    (h : EventInfiniteRank P p μ T U) :
    ∃ w : InfiniteRankCut P p μ T U, 0 < μ w.patch := by
  classical
  obtain ⟨D,hDU,hD,hDp,C,hC,hcd,hρ⟩ := h U Subset.rfl hU hpos 2
  let T₁ := T \ C 0
  let T₂ := T \ C 1
  have he : T₁ ∪ T₂ = T := by
    ext x
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases h0 : x ∈ C 0
      · exact Or.inr ⟨hx,fun h1 => disjoint_left.mp (hcd (by decide : (0 : Fin 2) ≠ 1)) h0 h1⟩
      · exact Or.inl ⟨hx,h0⟩
  obtain ⟨A,B,hA,hB,hcov,ha,hb⟩ := eventInfinite_union_cover P hp μ hP hFull
    (hT.diff (hC 0).1) (hT.diff (hC 1).1) hD (he.symm ▸ h.localize hDU)
  have hw (i : Fin 2) {E : Set X} (hE : MeasurableSet E) (hEp : 0 < μ (D ∩ E))
      (hf : EventInfiniteRank P p μ (T \ C i) E) :
      ∃ w : InfiniteRankCut P p μ T U, 0 < μ w.patch := by
    obtain ⟨ρ,hr,hz⟩ := hρ i
    have hrow : SupportedBaseRow P p μ D (C i) ρ := ⟨hr,hz⟩
    exact ⟨⟨D ∩ E,inter_subset_left.trans hDU,hD.inter hE,C i,(hC i).2,(hC i).1,
      ρ.restrict (p ⁻¹' (D ∩ E)),hrow.localize hp (hD.inter hE) inter_subset_left,
      hf.localize inter_subset_right⟩,hEp⟩
  by_cases ha' : 0 < μ (D ∩ A)
  · exact hw 0 hA ha' ha
  · apply hw 1 hB _ hb
    by_contra hb'
    have hz := measure_union_null (nonpos_iff_eq_zero.mp (le_of_not_gt ha'))
      (measure_union_null (nonpos_iff_eq_zero.mp (le_of_not_gt hb')) hcov)
    exact hDp.ne' (measure_mono_null (fun x hx => if h : x ∈ A then Or.inl ⟨hx,h⟩ else
      if h' : x ∈ B then Or.inr (Or.inl ⟨hx,h'⟩) else Or.inr (Or.inr ⟨hx,not_or.mpr ⟨h,h'⟩⟩)) hz)

private def InfiniteRankCut.empty (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (T : Set S) (U : Set X) : InfiniteRankCut P p μ T U where
  patch := ∅
  patch_sub := empty_subset U
  patch_measurable := MeasurableSet.empty
  cell := ∅
  cell_sub := empty_subset T
  cell_measurable := MeasurableSet.empty
  row := 0
  supported := ⟨⟨CountablyGeneratedAC.zero _,by rw [Measure.map_zero,Measure.restrict_empty]⟩,by simp⟩
  residual := by
    intro B hB _ hp
    have he := subset_empty_iff.mp hB
    rw [he,measure_empty] at hp
    exact (lt_irrefl _ hp).elim

theorem splitEventInfiniteRank
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {T : Set S} (hT : MeasurableSet T) {U : Set X} (hU : MeasurableSet U)
    (hinf : EventInfiniteRank P p μ T U) :
    ∃ C ⊆ T ∩ p ⁻¹' U, MeasurableSet C ∧
      (∃ ρ, SupportedBaseRow P p μ U C ρ) ∧ EventInfiniteRank P p μ (T \ C) U := by
  classical
  let I := InfiniteRankCut P p μ T U
  let V (i : I) := i.patch
  obtain ⟨J,hJ,hJV⟩ := finiteMeasure_countable_essential_cover μ V (fun i => i.patch_measurable)
  let : Countable J := hJ.to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
  let G (i : Option J) : I := i.elim (InfiniteRankCut.empty P p μ T U) Subtype.val
  let d (i : ℕ) := G (f i)
  let F (i : ℕ) := (d i).patch
  let B (i : ℕ) := disjointed F i
  have hF (i : ℕ) : MeasurableSet (F i) := (d i).patch_measurable
  have hB (i : ℕ) : MeasurableSet (B i) := MeasurableSet.disjointed hF _
  have hBF (i : ℕ) : B i ⊆ F i := disjointed_le F _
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
  have hCover : μ (U \ ⋃ i, F i) = 0 := by
    by_contra hn
    let E := U \ ⋃ i, F i
    have hE : MeasurableSet E := hU.diff (MeasurableSet.iUnion hF)
    obtain ⟨a,ha⟩ := infiniteRankCut_local P hp μ hP hFull hT hE (bot_lt_iff_ne_bot.mpr hn)
      (hinf.localize sdiff_subset)
    let w : I := ⟨a.patch,a.patch_sub.trans sdiff_subset,a.patch_measurable,a.cell,a.cell_sub,
      a.cell_measurable,a.row,a.supported,a.residual⟩
    have he : V w \ (⋃ j : J, V j.1) = a.patch := by
      rw [← hFV]
      exact subset_antisymm sdiff_subset (fun x hx => ⟨hx,(a.patch_sub hx).2⟩)
    exact ha.ne' (he ▸ hJV w)
  have hCoverB : μ (U \ ⋃ i, B i) = 0 := by simpa only [B,iUnion_disjointed] using hCover
  let C (i : ℕ) := (d i).cell ∩ p ⁻¹' B i
  let ρ (i : ℕ) := (d i).row.restrict (p ⁻¹' B i)
  have hC (i) : MeasurableSet (C i) := (d i).cell_measurable.inter (hp (hB i))
  have hr (i) : SupportedBaseRow P p μ (B i) (C i) (ρ i) := by
    have hσ := (d i).supported.localize hp (hB i) (hBF i)
    refine ⟨hσ.1,?_⟩
    rw [show (C i)ᶜ = (d i).cellᶜ ∪ (p ⁻¹' B i)ᶜ from compl_inter _ _]
    exact measure_union_null hσ.2 (by
      change ((d i).row.restrict (p ⁻¹' B i)) ((p ⁻¹' B i)ᶜ) = 0
      rw [Measure.restrict_apply (hp (hB i)).compl,compl_inter_self,measure_empty])
  refine ⟨⋃ i, C i, ?_,MeasurableSet.iUnion hC,⟨Measure.sum ρ,⟨?_,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(d i).cell_sub hi.1,(d i).patch_sub (hBF i hi.2)⟩
  · exact CountablyGeneratedAC.sum (fun i => (hr i).1.1)
  · rw [Measure.map_sum hp.aemeasurable]
    have he : (Measure.sum fun i => (ρ i).map p) = μ.restrict (⋃ i, B i) := by
      rw [Measure.restrict_iUnion (disjoint_disjointed F) hB]
      exact congrArg Measure.sum (funext (fun i => (hr i).1.2))
    rw [he]
    apply Measure.restrict_congr_set
    have hab : ∀ᵐ x ∂μ, ¬ (x ∈ U ∧ x ∉ ⋃ i, B i) := by
      apply ae_iff.mpr
      rw [show {x | ¬ ¬ (x ∈ U ∧ x ∉ ⋃ i, B i)} = U \ ⋃ i, B i by
        ext x; simp [Set.mem_sdiff]]
      exact hCoverB
    filter_upwards [hab] with x hx
    exact propext ⟨fun h => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact (d i).patch_sub (hBF i hi),fun h => by by_contra hn; exact hx ⟨h,hn⟩⟩
  · rw [Measure.sum_apply _ (MeasurableSet.iUnion hC).compl]
    exact ENNReal.tsum_eq_zero.mpr (fun i => measure_mono_null
      (compl_subset_compl.mpr (subset_iUnion C i)) (hr i).2)
  · intro E hEU hE hEp n
    have hit : ∃ i, 0 < μ (E ∩ B i) := by
      by_contra hn
      have he : μ (E ∩ ⋃ i, B i) = 0 := by
        rw [inter_iUnion]
        exact measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (le_of_not_gt (fun h => hn ⟨i,h⟩)))
      exact hEp.ne' (measure_mono_null (fun x hx => if h : x ∈ ⋃ i, B i then
        Or.inl ⟨hx,h⟩ else Or.inr ⟨hEU hx,h⟩) (measure_union_null he hCoverB))
    obtain ⟨i,hi⟩ := hit
    have ho := (d i).residual (E ∩ B i) (inter_subset_right.trans (hBF i)) (hE.inter (hB i)) hi n
    have hc := rankObservedOn_localize_cells hp (hB i) inter_subset_right ho
    apply rankObservedOn_base_mono _ (inter_subset_left : E ∩ B i ⊆ E)
    apply hc.mono
    intro C' hC'
    refine ⟨hC'.1,fun x hx => ⟨(hC'.2 hx).1.1,?_⟩⟩
    intro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    by_cases he : i = j
    · subst j
      exact (hC'.2 hx).1.2 hj.1
    · exact disjoint_left.mp (disjoint_disjointed F he) (hC'.2 hx).2 hj.2


private structure InfiniteRemainder (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (U : Set X) where
  event : Set S
  measurable : MeasurableSet event
  infinite : EventInfiniteRank P p μ event U

private structure InfiniteStep (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (U : Set X) (v : InfiniteRemainder P p μ U) where
  cell : Set S
  sub : cell ⊆ v.event ∩ p ⁻¹' U
  measurable : MeasurableSet cell
  row : Measure S
  supported : SupportedBaseRow P p μ U cell row
  residual : EventInfiniteRank P p μ (v.event \ cell) U

theorem infiniteRank_disjoint_rows
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {T : Set S} (hT : MeasurableSet T) {U : Set X} (hU : MeasurableSet U)
    (hinf : EventInfiniteRank P p μ T U) :
    ∃ C : ℕ → Set S, (∀ i, C i ⊆ T ∩ p ⁻¹' U) ∧
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∃ ρ : ℕ → Measure S, ∀ i, SupportedBaseRow P p μ U (C i) (ρ i) := by
  classical
  have ex (v : InfiniteRemainder P p μ U) : Nonempty (InfiniteStep P p μ U v) := by
    obtain ⟨C,hC,hCm,⟨ρ,hρ⟩,hr⟩ := splitEventInfiniteRank P hp μ hP hFull v.measurable hU v.infinite
    exact ⟨⟨C,hC,hCm,ρ,hρ,hr⟩⟩
  let step (v : InfiniteRemainder P p μ U) := Classical.choice (ex v)
  let next (v : InfiniteRemainder P p μ U) : InfiniteRemainder P p μ U :=
    ⟨v.event \ (step v).cell,v.measurable.diff (step v).measurable,(step v).residual⟩
  let v (i : ℕ) : InfiniteRemainder P p μ U := Nat.rec ⟨T,hT,hinf⟩ (fun _ => next) i
  have hanti : Antitone (fun i => (v i).event) :=
    antitone_nat_of_succ_le (fun i => show (v i).event \ (step (v i)).cell ⊆ (v i).event from sdiff_subset)
  let C (i : ℕ) := (step (v i)).cell
  refine ⟨C,fun i x hx => ⟨hanti (Nat.zero_le i) ((step (v i)).sub hx).1,
      ((step (v i)).sub hx).2⟩,fun i => (step (v i)).measurable,?_,
    fun i => (step (v i)).row,fun i => (step (v i)).supported⟩
  · intro i j hij
    have hs (i j : ℕ) (h : i < j) : Disjoint (C i) (C j) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hy' : x ∈ (v (i+1)).event :=
        hanti (Nat.succ_le_of_lt h) ((step (v j)).sub hy).1
      exact hy'.2 hx
    rcases lt_or_gt_of_ne hij with h | h
    · exact hs i j h
    · exact (hs j i h).symm

structure DisjointLabelRows (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : ℕ → Set X) where
  carrier : ℕ → Set S
  carrier_measurable : ∀ j, MeasurableSet (carrier j)
  carrier_sub : ∀ j, carrier j ⊆ p ⁻¹' (A j)
  disjoint : Pairwise (Function.onFun Disjoint carrier)
  row : ℕ → Measure S
  supported : ∀ j, SupportedBaseRow P p μ (A j) (carrier j) (row j)

omit [MeasurableSpace X] in
theorem rankInfinity_disjoint_finite
    {R : ℕ → Set X} :
    Disjoint (⋃ n, R n \ R (n+1)) (⋂ n, R n) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact hn.2 (mem_iInter.mp hx' (n+1))

omit [MeasurableSpace X] in
theorem rankLevel_finite_or_infinite {R : ℕ → Set X} (hR : Antitone R) (j : ℕ) :
    (((⋃ n, R n \ R (n+1)) ∩ R j) ∪ ⋂ n, R n) = R j := by
  classical
  ext x
  constructor
  · exact fun h => h.elim And.right (fun h => mem_iInter.mp h j)
  · intro hx
    by_cases h : ∀ n, x ∈ R n
    · exact Or.inr (mem_iInter.mpr h)
    · obtain ⟨k,hk⟩ := not_forall.mp h
      let l := Nat.find (show ∃ n, x ∉ R n from ⟨k,hk⟩)
      have hl : x ∉ R l := Nat.find_spec (show ∃ n, x ∉ R n from ⟨k,hk⟩)
      have hne : l ≠ 0 := fun he => hl (he ▸ hR (Nat.zero_le j) hx)
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hnl : n < l := by simp [hn]
      have hprev : x ∈ R n := by
        by_contra hb
        exact Nat.find_min (show ∃ n, x ∉ R n from ⟨k,hk⟩) hnl hb
      exact Or.inl ⟨mem_iUnion.mpr ⟨n,hprev,by
        change x ∉ R n.succ
        exact hn ▸ hl⟩,hx⟩


/-- The actual signed band on the finite stratum is generated by the
restrictions of the same maximal rows, not a second system. -/
def MaximalLabelExhausts {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (L : Set X) : Prop :=
  (∀ ν : Measure S, CountablyGeneratedAC P ν →
    ν.restrict (p ⁻¹' L) = Measure.sum (fun j => ν.restrict (z.carrier j ∩ p ⁻¹' L))) ∧
  (∀ ν : Measure S,
    CountablyGeneratedAC (fun j => (z.row j).restrict (p ⁻¹' L)) ν ↔
      CountablyGeneratedAC P ν ∧ ν.restrict (p ⁻¹' L) = ν)

theorem maximalDisjointLabelRows
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ z : DisjointLabelRows P p μ (fun j => R (j+1)),
        MaximalLabelExhausts z (⋃ n, R n \ R (n+1)) := by
  classical
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  let L := ⋃ n, R n \ R (n+1)
  let U := ⋂ n, R n
  let A (j : ℕ) := L ∩ R (j+1)
  have hL : MeasurableSet L := MeasurableSet.iUnion (fun n => (hLevel n).1.diff (hLevel (n+1)).1)
  have hU : MeasurableSet U := MeasurableSet.iInter (fun n => (hLevel n).1)
  have hLU : Disjoint L U := rankInfinity_disjoint_finite
  have hInf : EventInfiniteRank P p μ (Set.univ : Set S) U := by
    intro B hBU hB hBp n
    have he : B ∩ R n = B := inter_eq_left.mpr (fun x hx => mem_iInter.mp (hBU hx) n)
    have hh := ((hLevel n).2 _ hB).mp (by rwa [he])
    exact hh.mono (fun _ h => ⟨h,subset_univ _⟩)
  obtain ⟨C,hC,hCm,hCd,ρ,hρ⟩ := infiniteRank_disjoint_rows P hp μ hP hFull
    MeasurableSet.univ hU hInf
  let W (j : ℕ) := z.carrier j ∩ p ⁻¹' A j
  let D (j : ℕ) := W j ∪ C j
  have hAm (j) : MeasurableSet (A j) := hL.inter (hLevel (j+1)).1
  have hWm (j) : MeasurableSet (W j) := (z.measurableCarrier j).inter (hp (hAm j))
  have hd (j k : ℕ) : Disjoint (W j) (C k) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hLU hx.2.1 (hC k hy).2
  have hWd : Pairwise (Function.onFun Disjoint W) := fun j k hjk =>
    (z.disjoint hjk).mono inter_subset_left inter_subset_left
  refine ⟨R,hR,hLevel,
    ⟨D,fun j => (hWm j).union (hCm j),?_,?_,fun j => z.row j + ρ j,?_⟩,?_⟩
  · intro j x hx
    exact hx.elim (fun h => h.2.2) (fun h => mem_iInter.mp (hC j h).2 (j+1))
  · intro j k hjk
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hWd hjk,hd j k⟩,
      disjoint_union_right.mpr ⟨(hd k j).symm,hCd hjk⟩⟩
  · intro j
    have hrz : z.row j (p ⁻¹' (A j)ᶜ) = 0 := by
      rw [← Measure.map_apply hp (hAm j).compl,z.marginal,Measure.restrict_apply (hAm j).compl,
        compl_inter_self,measure_empty]
    have hzw : z.row j (W j)ᶜ = 0 := by
      rw [show (W j)ᶜ = (z.carrier j)ᶜ ∪ (p ⁻¹' A j)ᶜ from compl_inter _ _,← preimage_compl]
      exact measure_union_null (z.supported j) hrz
    refine ⟨⟨(z.generated j).add (hρ j).1.1,?_⟩,?_⟩
    · rw [Measure.map_add _ _ hp,z.marginal,(hρ j).1.2,← Measure.restrict_union]
      · exact congrArg (Measure.restrict μ) (rankLevel_finite_or_infinite hR (j+1))
      · exact hLU.mono inter_subset_left Subset.rfl
      · exact hU
    · rw [Measure.add_apply]
      exact add_eq_zero.mpr ⟨measure_mono_null (compl_subset_compl.mpr subset_union_left) hzw,
        measure_mono_null (compl_subset_compl.mpr subset_union_right) (hρ j).2⟩
  · change MaximalLabelExhausts _ L
    have hDL (j : ℕ) : D j ∩ p ⁻¹' L ⊆ z.carrier j := by
      intro x hx
      exact hx.1.elim And.left (fun hy => False.elim (disjoint_left.mp hLU hx.2 (hC j hy).2))
    have hdecomp (ν : Measure S) (hν : CountablyGeneratedAC P ν) :
        ν.restrict (p ⁻¹' L) = Measure.sum (fun j => ν.restrict (D j ∩ p ⁻¹' L)) := by
      rw [z.decompose ν hν]
      apply congrArg Measure.sum
      funext j
      apply le_antisymm _ (Measure.restrict_mono (fun x hx => hx.1.elim And.left (fun hy =>
        False.elim (disjoint_left.mp hLU hx.2 (hC j hy).2))) le_rfl)
      have hrA : ν.restrict (z.carrier j) (p ⁻¹' (A j)ᶜ) = 0 := by
        have h_ac := z.coordinate_ac hν j
        apply h_ac
        rw [← Measure.map_apply hp (hAm j).compl,z.marginal,Measure.restrict_apply (hAm j).compl,
          compl_inter_self,measure_empty]
      have he : (ν.restrict (z.carrier j)).restrict (p ⁻¹' A j) = ν.restrict (z.carrier j) :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (show ν.restrict (z.carrier j) (p ⁻¹' A j)ᶜ = 0 from hrA))
      rw [← he,Measure.restrict_restrict (hp (hAm j)),inter_comm]
      apply Measure.restrict_mono _ le_rfl
      intro x hx
      exact ⟨Or.inl hx,hx.2.1⟩
    refine ⟨hdecomp,fun ν => ⟨?_,?_⟩⟩
    · intro hν
      have hmem (j : ℕ) : CountablyGeneratedAC P ((z.row j + ρ j).restrict (p ⁻¹' L)) :=
        ((z.generated j).add (hρ j).1.1).mono Measure.restrict_le_self
      refine ⟨hν.of_generators hmem,?_⟩
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      obtain ⟨J,hJ,hν⟩ := hν
      let : Countable J := hJ.to_subtype
      apply hν
      change (Measure.sum (fun j : J => (z.row j.1 + ρ j.1).restrict (p ⁻¹' L))) (p ⁻¹' L)ᶜ = 0
      rw [Measure.sum_apply _ (hp hL).compl]
      apply ENNReal.tsum_eq_zero.mpr
      intro j
      rw [Measure.restrict_apply (hp hL).compl,compl_inter_self,measure_empty]
    · rintro ⟨hν,he⟩
      have hac (j : ℕ) : ν.restrict (D j ∩ p ⁻¹' L) ≪ (z.row j + ρ j).restrict (p ⁻¹' L) := by
        let cut := ν.restrict (D j ∩ p ⁻¹' L)
        have hfull : cut.restrict (p ⁻¹' L) = cut := by
          dsimp only [cut]
          rw [Measure.restrict_restrict (hp hL),inter_eq_right.mpr inter_subset_right]
        have ha : cut ≪ z.row j :=
          (Measure.restrict_mono (hDL j) (le_rfl (a := ν))).absolutelyContinuous.trans (z.coordinate_ac hν j)
        apply Measure.AbsolutelyContinuous.mk
        intro E hE h0
        change cut E = 0
        rw [← hfull,Measure.restrict_apply hE]
        apply ha
        rw [Measure.restrict_apply hE] at h0
        exact (le_add_of_nonneg_right (bot_le : (0 : Measure S) ≤ ρ j)).absolutelyContinuous h0
      rw [← he,hdecomp ν hν]
      exact CountablyGeneratedAC.sum (fun j =>
        (CountablyGeneratedAC.generator (fun j => (z.row j + ρ j).restrict (p ⁻¹' L)) j).trans_ac (hac j))

theorem MaximalLabelExhausts.signed
    {P : Y → Measure S} {p : S → X} {μ : Measure X} {A : ℕ → Set X}
    {z : DisjointLabelRows P p μ A} {L : Set X} (h : MaximalLabelExhausts z L)
    (s : SignedMeasure S) :
    s ∈ signedGeneratedBand (fun j => (z.row j).restrict (p ⁻¹' L)) ↔
      s ∈ signedGeneratedBand P ∧ s.totalVariation.restrict (p ⁻¹' L) = s.totalVariation :=
  h.2 s.totalVariation

#print axioms MaximalLabelExhausts.signed
#print axioms rankObservedOn_union_bound
#print axioms splitEventInfiniteRank
#print axioms infiniteRank_disjoint_rows
#print axioms maximalDisjointLabelRows


def labelInject (j : ℕ) (x : X) : ℕ × X := (j,x)

def labelSlice (j : ℕ) : Set (ℕ × X) := {z | z.1 = j}

theorem labelInject_measurable (j : ℕ) : Measurable (labelInject (X := X) j) :=
  measurable_const.prodMk measurable_id

theorem labelSlice_measurable (j : ℕ) : MeasurableSet (labelSlice (X := X) j) :=
  measurable_fst (measurableSet_singleton j)

omit [MeasurableSpace X] in
theorem labelSlice_disjoint : Pairwise (Function.onFun Disjoint (labelSlice (X := X))) := by
  intro i j hij
  exact disjoint_left.mpr (fun z hi hj => hij (hi.symm.trans hj))

omit [MeasurableSpace X] in
theorem labelSlice_cover : (⋃ j, labelSlice (X := X) j) = univ :=
  eq_univ_of_forall (fun z => mem_iUnion.mpr ⟨z.1,rfl⟩)

noncomputable def labelLaw (μ : Measure X) (A : ℕ → Set X) (j : ℕ) : Measure (ℕ × X) :=
  (μ.restrict (A j)).map (labelInject j)

instance labelLaw_finite (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X) (j : ℕ) :
    IsFiniteMeasure (labelLaw μ A j) := by
  unfold labelLaw
  infer_instance

theorem labelLaw_base (μ : Measure X) (A : ℕ → Set X) (j : ℕ) :
    (labelLaw μ A j).map Prod.snd = μ.restrict (A j) := by
  rw [labelLaw,Measure.map_map measurable_snd (labelInject_measurable _)]
  exact Measure.map_id

theorem labelLaw_supported (μ : Measure X) (A : ℕ → Set X) (j : ℕ) :
    labelLaw μ A j (labelSlice j)ᶜ = 0 := by
  rw [labelLaw,Measure.map_apply (labelInject_measurable _) (labelSlice_measurable _).compl]
  rw [show labelInject j ⁻¹' (labelSlice j)ᶜ = ∅ by ext; simp [labelSlice,labelInject],measure_empty]

noncomputable def labelNormalForm (μ : Measure X) (A : ℕ → Set X) :
    PositiveSimplexNormalForm (labelLaw μ A) Prod.snd μ univ A where
  carrier := labelSlice
  measurableCarrier := labelSlice_measurable
  disjoint := labelSlice_disjoint
  row := labelLaw μ A
  generated := CountablyGeneratedAC.generator _
  supported := labelLaw_supported μ A
  marginal := labelLaw_base μ A
  trace := by
    intro j C hC
    refine ⟨labelInject j ⁻¹' C,labelInject_measurable j hC,?_⟩
    filter_upwards [ae_iff.mpr (labelLaw_supported μ A j)] with z hz
    have h : labelInject j z.2 = z := Prod.ext hz.symm rfl
    show (z ∈ C) = (labelInject j z.2 ∈ C)
    rw [h]
  originalDomination := by
    intro j i
    by_cases h : j = i
    · subst i
      exact Measure.restrict_le_self
    · have hz : labelLaw μ A j (labelSlice i) = 0 := measure_mono_null
        (disjoint_left.mp (labelSlice_disjoint h).symm) (labelLaw_supported μ A j)
      rw [Measure.restrict_eq_zero.mpr hz]
      exact bot_le
  decompose := by
    intro ν _
    rw [preimage_univ,← labelSlice_cover,Measure.restrict_iUnion labelSlice_disjoint labelSlice_measurable]

theorem labelLaw_generated_iff (μ : Measure X) (A : ℕ → Set X) (ν : Measure (ℕ × X)) :
    CountablyGeneratedAC (labelLaw μ A) ν ↔ ν ≪ Measure.sum (labelLaw μ A) := by
  constructor
  · rintro ⟨J,hJ,h⟩
    apply h.trans
    intro E hE
    rw [Measure.sum_apply_of_countable] at hE ⊢
    exact ENNReal.tsum_eq_zero.mpr (fun j => ENNReal.tsum_eq_zero.mp hE j.1)
  · intro h
    refine ⟨univ,countable_univ,h.trans ?_⟩
    intro E hE
    rw [Measure.sum_apply_of_countable] at hE ⊢
    exact ENNReal.tsum_eq_zero.mpr (fun j => ENNReal.tsum_eq_zero.mp hE ⟨j,mem_univ _⟩)

theorem labelCoordinate_ac {μ : Measure X} {A : ℕ → Set X} {ν : Measure (ℕ × X)}
    (hν : CountablyGeneratedAC (labelLaw μ A) ν) (j : ℕ) :
    (ν.restrict (labelSlice j)).map Prod.snd ≪ μ.restrict (A j) := by
  rw [← labelLaw_base μ A j]
  exact ((labelNormalForm μ A).coordinate_ac hν j).map measurable_snd

theorem labelCoordinate_embed (ν : Measure (ℕ × X)) (j : ℕ) :
    ((ν.restrict (labelSlice j)).map Prod.snd).map (labelInject j) = ν.restrict (labelSlice j) := by
  rw [Measure.map_map (labelInject_measurable _) measurable_snd]
  calc
    _ = (ν.restrict (labelSlice j)).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (labelSlice_measurable (X := X) j)] with z hz
      exact Prod.ext hz.symm rfl
    _ = _ := Measure.map_id

private theorem measure_sum_add' {V : Type*} [MeasurableSpace V] (u v : ℕ → Measure V) :
    Measure.sum (fun j => u j + v j) = Measure.sum u + Measure.sum v := by
  ext E hE
  rw [Measure.sum_apply _ hE,Measure.add_apply,Measure.sum_apply _ hE,Measure.sum_apply _ hE]
  simp only [Measure.add_apply,ENNReal.tsum_add]

private theorem measure_sum_smul' {V : Type*} [MeasurableSpace V] (c : NNReal) (u : ℕ → Measure V) :
    Measure.sum (fun j => c • u j) = c • Measure.sum u := by
  ext E hE
  rw [Measure.sum_apply _ hE,Measure.smul_apply,Measure.sum_apply _ hE]
  simp only [Measure.smul_apply]
  change (∑' i, (c : ℝ≥0∞) * u i E) = (c : ℝ≥0∞) * ∑' i, u i E
  exact ENNReal.tsum_mul_left

noncomputable def readLabelIndex {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (s : S) : ℕ := by
  classical
  exact if h : ∃ j, s ∈ z.carrier j then Classical.choose h else 0

theorem readLabelIndex_eq {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) {j : ℕ} {s : S} (h : s ∈ z.carrier j) :
    readLabelIndex z s = j := by
  classical
  rw [readLabelIndex,dite_eq_left (show ∃ i, s ∈ z.carrier i from ⟨j,h⟩)]
  by_contra hn
  exact disjoint_left.mp (z.disjoint hn) (Classical.choose_spec (show ∃ i, s ∈ z.carrier i from ⟨j,h⟩)) h

theorem readLabelIndex_fibre {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (j : ℕ) :
    readLabelIndex z ⁻¹' {j} = z.carrier j ∪ (if j = 0 then (⋃ i, z.carrier i)ᶜ else ∅) := by
  classical
  ext s
  by_cases hs : ∃ i, s ∈ z.carrier i
  · obtain ⟨i,hi⟩ := hs
    have hc : s ∈ ⋃ k, z.carrier k := mem_iUnion.mpr ⟨i,hi⟩
    by_cases hj : j = 0
    · simp only [ite_eq_left hj,mem_preimage,mem_singleton_iff,mem_union,mem_compl_iff,hc,not_true_eq_false,or_false]
      exact ⟨fun h => (by rw [readLabelIndex_eq z hi] at h; exact h ▸ hi),
        readLabelIndex_eq z⟩
    · simp only [ite_eq_right hj,mem_preimage,mem_singleton_iff,mem_union,notMem_empty,or_false]
      exact ⟨fun h => (by rw [readLabelIndex_eq z hi] at h; exact h ▸ hi),
        readLabelIndex_eq z⟩
  · have hi : ∀ i, s ∉ z.carrier i := not_exists.mp hs
    have hc : s ∉ ⋃ i, z.carrier i := by simp only [mem_iUnion,not_exists]; exact hi
    by_cases hj : j = 0
    · simp [readLabelIndex,hj,hi]
    · simp [readLabelIndex,hj,Ne.symm hj,hi]

theorem readLabelIndex_measurable {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) :
    Measurable (readLabelIndex z) := by
  classical
  intro E _
  have he : readLabelIndex z ⁻¹' E = ⋃ i : E, readLabelIndex z ⁻¹' {i.1} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_singleton_iff]
    constructor
    · exact fun h => ⟨⟨readLabelIndex z x,h⟩,rfl⟩
    · rintro ⟨i,hi⟩
      exact hi.symm ▸ i.2
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  rw [readLabelIndex_fibre]
  apply (z.carrier_measurable i).union
  split
  · exact (MeasurableSet.iUnion z.carrier_measurable).compl
  · exact MeasurableSet.empty

noncomputable def readLabel {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (s : S) : ℕ × X :=
  (readLabelIndex z s,p s)

theorem readLabel_measurable {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (hp : Measurable p) :
    Measurable (readLabel z) :=
  (readLabelIndex_measurable z).prodMk hp

theorem readLabel_allowed {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (hA0 : A 0 = univ) (s : S) :
    p s ∈ A (readLabelIndex z s) := by
  classical
  by_cases hs : ∃ i, s ∈ z.carrier i
  · obtain ⟨j,hj⟩ := hs
    rw [readLabelIndex_eq z hj]
    exact z.carrier_sub j hj
  · simp [readLabelIndex,hs,hA0]


namespace DisjointLabelRows

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {A : ℕ → Set X} (z : DisjointLabelRows P p μ A)

noncomputable def insertLabelPart (ν : Measure (ℕ × X)) (j : ℕ) : Measure S :=
  baseDensityRow p (μ.restrict (A j)) (z.row j) ((ν.restrict (labelSlice j)).map Prod.snd)

noncomputable def insertLabel (ν : Measure (ℕ × X)) : Measure S :=
  Measure.sum (z.insertLabelPart ν)

omit [IsFiniteMeasure μ] in
theorem insertLabelPart_ac (ν : Measure (ℕ × X)) (j : ℕ) :
    z.insertLabelPart ν j ≪ z.row j := baseDensityRow_AC _ _ _ _

theorem insertLabel_marginal (hp : Measurable p) (ν : Measure (ℕ × X)) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (labelLaw μ A) ν) :
    (z.insertLabel ν).map p = ν.map Prod.snd := by
  rw [insertLabel,Measure.map_sum hp.aemeasurable]
  have he (j : ℕ) : (z.insertLabelPart ν j).map p = (ν.restrict (labelSlice j)).map Prod.snd :=
    baseDensityRow_map hp (z.supported j).1.2 (labelCoordinate_ac hν j)
  simp_rw [he]
  rw [← Measure.map_sum measurable_snd.aemeasurable,
    ← Measure.restrict_iUnion labelSlice_disjoint labelSlice_measurable,labelSlice_cover,Measure.restrict_univ]

noncomputable def insertLabelArrow (hp : Measurable p) :
    PositiveBandArrow (labelLaw μ A) P where
  map ν := z.insertLabel ν
  finite := by
    intro ν hfin hν
    exact measure_solidHull_finite hp (z.insertLabel_marginal hp ν hν).le
  mem := by
    intro ν _ _
    exact CountablyGeneratedAC.sum (fun j => (z.supported j).1.1.trans_ac (z.insertLabelPart_ac ν j))
  add := by
    intro ν η hν hη
    change Measure.sum (fun j => z.insertLabelPart (ν + η) j) =
      Measure.sum (z.insertLabelPart ν) + Measure.sum (z.insertLabelPart η)
    have he (j : ℕ) : z.insertLabelPart (ν + η) j = z.insertLabelPart ν j + z.insertLabelPart η j := by
      rw [insertLabelPart,Measure.restrict_add,Measure.map_add _ _ measurable_snd]
      exact baseDensityRow_add hp (z.supported j).1.2 _ _
    simp_rw [he]
    exact measure_sum_add' _ _
  smul := by
    intro c ν hν
    change Measure.sum (fun j => z.insertLabelPart (c • ν) j) = c • Measure.sum (z.insertLabelPart ν)
    have he (j : ℕ) : z.insertLabelPart (c • ν) j = c • z.insertLabelPart ν j := by
      rw [insertLabelPart,Measure.restrict_smul,Measure.map_smul _ measurable_snd.aemeasurable]
      exact baseDensityRow_smul hp (z.supported j).1.2 c _
    simp_rw [he]
    exact measure_sum_smul' _ _

omit [IsFiniteMeasure μ] in
theorem readLabel_marginal (hp : Measurable p) (ν : Measure S) :
    (ν.map (readLabel z)).map Prod.snd = ν.map p := by
  rw [Measure.map_map measurable_snd (readLabel_measurable z hp)]
  rfl

omit [IsFiniteMeasure μ] in
theorem readLabel_generated (hp : Measurable p) (hP : ∀ y, (P y).map p = μ)
    (hAm : ∀ j, MeasurableSet (A j)) (hA0 : A 0 = univ)
    (ν : Measure S) (hν : CountablyGeneratedAC P ν) :
    CountablyGeneratedAC (labelLaw μ A) (ν.map (readLabel z)) := by
  apply (labelLaw_generated_iff μ A _).mpr
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  have hz' (j : ℕ) : μ (labelInject j ⁻¹' E ∩ A j) = 0 := by
    have h := ENNReal.tsum_eq_zero.mp ((Measure.sum_apply _ hE).symm.trans hz) j
    rwa [labelLaw,Measure.map_apply (labelInject_measurable _) hE,
      Measure.restrict_apply (labelInject_measurable _ hE)] at h
  let F := ⋃ j, labelInject j ⁻¹' E ∩ A j
  have hF : MeasurableSet F := MeasurableSet.iUnion (fun j =>
    (labelInject_measurable j hE).inter (hAm j))
  have h0 : μ F = 0 := measure_iUnion_null hz'
  rw [Measure.map_apply (readLabel_measurable z hp) hE]
  apply measure_mono_null (show readLabel z ⁻¹' E ⊆ p ⁻¹' F from ?_)
    (by rw [← Measure.map_apply hp hF]; exact generatedAC_map_dominated hν hp hP h0)
  intro s hs
  exact mem_iUnion.mpr ⟨readLabelIndex z s,hs,readLabel_allowed z hA0 s⟩

noncomputable def decodeLabelArrow (hp : Measurable p) (hP : ∀ y, (P y).map p = μ)
    (hAm : ∀ j, MeasurableSet (A j)) (hA0 : A 0 = univ) :
    PositiveBandArrow P (labelLaw μ A) where
  map ν := ν.map (readLabel z)
  finite := by intro ν _ _; infer_instance
  mem := by intro ν _ hν; exact z.readLabel_generated hp hP hAm hA0 ν hν
  add := by intro ν η _ _; exact Measure.map_add ν η (readLabel_measurable z hp)
  smul := by intro c ν _; exact Measure.map_smul c (readLabel_measurable z hp).aemeasurable

theorem readLabel_insertLabel (hp : Measurable p) (ν : Measure (ℕ × X)) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (labelLaw μ A) ν) :
    (z.insertLabel ν).map (readLabel z) = ν := by
  unfold insertLabel
  rw [Measure.map_sum (readLabel_measurable z hp).aemeasurable]
  have he (j : ℕ) : (z.insertLabelPart ν j).map (readLabel z) = ν.restrict (labelSlice j) := by
    have hrs : ∀ᵐ s ∂z.insertLabelPart ν j, s ∈ z.carrier j :=
      ae_iff.mpr (z.insertLabelPart_ac ν j (z.supported j).2)
    calc
      _ = (z.insertLabelPart ν j).map (labelInject j ∘ p) := by
        apply Measure.map_congr
        filter_upwards [hrs] with s hs
        exact Prod.ext (readLabelIndex_eq z hs) rfl
      _ = ((z.insertLabelPart ν j).map p).map (labelInject j) :=
        (Measure.map_map (labelInject_measurable _) hp).symm
      _ = _ := by
        rw [insertLabelPart,baseDensityRow_map hp (z.supported j).1.2 (labelCoordinate_ac hν j),
          labelCoordinate_embed]
  simp_rw [he]
  rw [← Measure.restrict_iUnion labelSlice_disjoint labelSlice_measurable,labelSlice_cover,Measure.restrict_univ]

end DisjointLabelRows


section SignedLabelSplit
variable {T : Type*} [MeasurableSpace T]
variable {I J : Type*} {G : I → Measure S} {H : J → Measure T}

private theorem positiveSigned_eq_posPart (s : SignedMeasure S) (hs : 0 ≤ s) :
    s.toJordanDecomposition.posPart.toSignedMeasure = s := by
  let h := (VectorMeasure.le_restrict_univ_iff_le _ _).mpr hs
  let a := s.toMeasureOfZeroLE univ MeasurableSet.univ h
  let D : JordanDecomposition S := ⟨a,0,Measure.MutuallySingular.zero_right⟩
  have he : s.toJordanDecomposition = D := by
    apply SignedMeasure.toJordanDecomposition_eq
    symm
    change a.toSignedMeasure - (0 : Measure S).toSignedMeasure = s
    rw [Measure.toSignedMeasure_zero,sub_zero]
    exact SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s h
  rw [he]
  exact SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s h

def SignedBandMapPositive (F : signedGeneratedBand G →ₗ[ℝ] signedGeneratedBand H) : Prop :=
  ∀ s, 0 ≤ s.1 → 0 ≤ (F s).1

def SignedBandMapBase (F : signedGeneratedBand G →ₗ[ℝ] signedGeneratedBand H)
    (q : S → X) (r : T → X) : Prop :=
  ∀ s E, MeasurableSet E → (F s).1 (r ⁻¹' E) = s.1 (q ⁻¹' E)

private theorem positiveBandArrow_toSignedLinear_positive (F : PositiveBandArrow G H) :
    SignedBandMapPositive F.toSignedLinear := by
  intro s hs
  let a := s.1.toJordanDecomposition.posPart
  have ha := ((signed_parts_sum G s.1).mp s.2).1
  have he : (⟨a.toSignedMeasure,signed_toSignedMeasure_mem G a ha⟩ : signedGeneratedBand G) = s :=
    Subtype.ext (positiveSigned_eq_posPart s.1 hs)
  rw [← he]
  change 0 ≤ F.signedVal _
  rw [F.signedVal_positive a ha]
  let : IsFiniteMeasure (F.map a) := F.finite a ha
  exact Measure.zero_le_toSignedMeasure _

private theorem positiveBandArrow_toSignedLinear_base (F : PositiveBandArrow G H)
    {q : S → X} {r : T → X} (hq : Measurable q) (hr : Measurable r)
    (hF : ∀ (a : Measure S) [IsFiniteMeasure a], CountablyGeneratedAC G a →
      (F.map a).map r = a.map q) :
    SignedBandMapBase F.toSignedLinear q r := by
  intro s E hE
  let a := s.1.toJordanDecomposition.posPart
  let b := s.1.toJordanDecomposition.negPart
  have h := (signed_parts_sum G s.1).mp s.2
  let : IsFiniteMeasure (F.map a) := F.finite a h.1
  let : IsFiniteMeasure (F.map b) := F.finite b h.2
  change F.signedVal s (r ⁻¹' E) = s.1 (q ⁻¹' E)
  rw [F.signedVal_diff s a b h.1 h.2 (signed_eq_diff_parts s.1)]
  conv_rhs => rw [signed_eq_diff_parts s.1]
  simp only [PositiveBandArrow.asSigned,_root_.sub_apply,Measure.toSignedMeasure_apply_measurable
    (hq hE),Measure.toSignedMeasure_apply_measurable (hr hE),measureReal_def]
  congr 2
  · rw [← Measure.map_apply hr hE,hF a h.1,Measure.map_apply hq hE]
  · rw [← Measure.map_apply hr hE,hF b h.2,Measure.map_apply hq hE]

private theorem signedBandMapPositive_mono {F : signedGeneratedBand G →ₗ[ℝ] signedGeneratedBand H}
    (hF : SignedBandMapPositive F) {u v : signedGeneratedBand G} (h : u.1 ≤ v.1) :
    (F u).1 ≤ (F v).1 := by
  have hh := hF (v-u) (show 0 ≤ v.1-u.1 from sub_nonneg.mpr h)
  have he := congrArg (fun w : signedGeneratedBand H => w.1) (F.map_sub v u)
  change (F (v-u)).1 = (F v).1 - (F u).1 at he
  rw [he] at hh
  exact sub_nonneg.mp hh

end SignedLabelSplit

structure RecoverableLabelSplit (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : ℕ → Set X) where
  insert : signedGeneratedBand (labelLaw μ A) →ₗ[ℝ] signedGeneratedBand P
  decode : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand (labelLaw μ A)
  insert_positive : SignedBandMapPositive insert
  decode_positive : SignedBandMapPositive decode
  insert_base : SignedBandMapBase insert Prod.snd p
  decode_base : SignedBandMapBase decode p Prod.snd
  recover : ∀ v, decode (insert v) = v

theorem recoverable_of_disjointLabelRows
    {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → Set X} (z : DisjointLabelRows P p μ A) (hp : Measurable p)
    (hP : ∀ y, (P y).map p = μ) (hA : ∀ j, MeasurableSet (A j)) (hA0 : A 0 = univ) :
    Nonempty (RecoverableLabelSplit P p μ A) := by
  let I := z.insertLabelArrow hp
  let D := z.decodeLabelArrow hp hP hA hA0
  refine ⟨⟨I.toSignedLinear,D.toSignedLinear,positiveBandArrow_toSignedLinear_positive I,
    positiveBandArrow_toSignedLinear_positive D,?_,?_,?_⟩⟩
  · apply positiveBandArrow_toSignedLinear_base I measurable_snd hp
    intro ν _ hν
    exact z.insertLabel_marginal hp ν hν
  · apply positiveBandArrow_toSignedLinear_base D hp measurable_snd
    intro ν _ _
    exact z.readLabel_marginal hp ν
  · apply PositiveBandArrow.signedVal_recover I D
    intro ν _ hν
    exact z.readLabel_insertLabel hp ν hν

private theorem singular_rows_measurable_carriers {ρ : ℕ → Measure S}
    (hρ : Pairwise (Function.onFun Measure.MutuallySingular ρ)) :
    ∃ C : ℕ → Set S, (∀ j, MeasurableSet (C j)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ ∀ j, ρ j (C j)ᶜ = 0 := by
  classical
  let V (i : ℕ) (j : {j : ℕ // j ≠ i}) := (hρ j.2).nullSet
  let B (i : ℕ) := ⋂ j : {j : ℕ // j ≠ i}, V i j
  have hB (i : ℕ) : MeasurableSet (B i) :=
    MeasurableSet.iInter (fun j => (hρ j.2).measurableSet_nullSet)
  have hBfull (i : ℕ) : ρ i (B i)ᶜ = 0 := by
    rw [show (B i)ᶜ = ⋃ j : {j : ℕ // j ≠ i}, (V i j)ᶜ from compl_iInter _]
    exact measure_iUnion_null (fun j => (hρ j.2).measure_compl_nullSet)
  have hBnull {i j : ℕ} (h : i ≠ j) : ρ i (B j) = 0 :=
    measure_mono_null (iInter_subset _ (⟨i,h⟩ : {k // k ≠ j})) (hρ h).measure_nullSet
  refine ⟨disjointed B,MeasurableSet.disjointed hB,disjoint_disjointed B,fun i => ?_⟩
  have hs : (disjointed B i)ᶜ ⊆ (B i)ᶜ ∪ ⋃ j : {j : ℕ // j < i}, B j := by
    intro x hx
    by_cases hb : x ∈ B i
    · right
      have he : disjointed B i = B i \ ⋃ j < i, B j := by rw [disjointed_apply,Finset.sup_eq_iSup]; simp only [Finset.mem_Iio,Set.iSup_eq_iUnion]
      rw [he] at hx
      have hu : x ∈ ⋃ j < i, B j := by by_contra hn; exact hx ⟨hb,hn⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      obtain ⟨hji,hxj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,hxj⟩
    · exact Or.inl hb
  exact measure_mono_null hs (measure_union_null (hBfull i)
    (measure_iUnion_null (fun j => hBnull (Nat.ne_of_gt j.2))))

theorem RecoverableLabelSplit.disjointRows
    {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → Set X} (z : RecoverableLabelSplit P p μ A) (hp : Measurable p)
    (hA : ∀ j, MeasurableSet (A j)) : Nonempty (DisjointLabelRows P p μ A) := by
  let a (j : ℕ) : signedGeneratedBand (labelLaw μ A) :=
    ⟨(labelLaw μ A j).toSignedMeasure,
      signed_toSignedMeasure_mem _ _ (CountablyGeneratedAC.generator _ j)⟩
  let ρ (j : ℕ) := (z.insert (a j)).1.toJordanDecomposition.posPart
  have hρ (j : ℕ) : (ρ j).toSignedMeasure = (z.insert (a j)).1 :=
    positiveSigned_eq_posPart _ (z.insert_positive _ (Measure.zero_le_toSignedMeasure _))
  have hg (j : ℕ) : CountablyGeneratedAC P (ρ j) :=
    ((signed_parts_sum P _).mp (z.insert (a j)).2).1
  have hm (j : ℕ) : (ρ j).map p = μ.restrict (A j) := by
    ext E hE
    have h := z.insert_base (a j) E hE
    change (z.insert (a j)).1 (p ⁻¹' E) = (labelLaw μ A j).toSignedMeasure (Prod.snd ⁻¹' E) at h
    rw [← hρ j,Measure.toSignedMeasure_apply_measurable (hp hE),
      Measure.toSignedMeasure_apply_measurable (measurable_snd hE),measureReal_def,measureReal_def,
      ← Measure.map_apply hp hE,← Measure.map_apply measurable_snd hE,labelLaw_base] at h
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp h
  have hd : Pairwise (Function.onFun Measure.MutuallySingular ρ) := by
    intro i j hij
    apply Measure.mutuallySingular_of_disjoint
    intro ν hνi hνj
    let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνi
    let νs : signedGeneratedBand P := ⟨ν.toSignedMeasure,
      signed_toSignedMeasure_mem _ _ ((hg i).mono hνi)⟩
    let v := (z.decode νs).1.toJordanDecomposition.posPart
    have hv : v.toSignedMeasure = (z.decode νs).1 :=
      positiveSigned_eq_posPart _ (z.decode_positive _ (Measure.zero_le_toSignedMeasure _))
    have hle (k : ℕ) (hk : ν ≤ ρ k) : v ≤ labelLaw μ A k := by
      apply (Measure.toSignedMeasure_le_toSignedMeasure_iff v (labelLaw μ A k)).mp
      rw [hv]
      change (z.decode νs).1 ≤ (a k).1
      rw [← z.recover (a k)]
      apply signedBandMapPositive_mono z.decode_positive
      rw [← hρ k]
      exact (Measure.toSignedMeasure_le_toSignedMeasure_iff ν (ρ k)).mpr hk
    have hs : labelLaw μ A i ⟂ₘ labelLaw μ A j := by
      exact ⟨(labelSlice i)ᶜ,(labelSlice_measurable i).compl,labelLaw_supported μ A i,
        by
          rw [compl_compl]
          exact measure_mono_null (disjoint_left.mp (labelSlice_disjoint hij)) (labelLaw_supported μ A j)⟩
    have hv0 : v ≤ ⊥ := hs.disjoint (hle _ hνi) (hle _ hνj)
    have hh := z.decode_base νs univ MeasurableSet.univ
    have hvZero : v.toSignedMeasure = 0 := (finite_signed_conversion_congr (show v = 0 from
      le_bot_iff.mp hv0)).trans Measure.toSignedMeasure_zero
    rw [preimage_univ,preimage_univ,← hv,hvZero,_root_.zero_apply] at hh
    have hn : ν univ = 0 := by
      have h := hh.symm
      change ν.toSignedMeasure univ = 0 at h
      rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,measureReal_def] at h
      exact ((ENNReal.toReal_eq_zero_iff (ν univ)).mp h).resolve_right (measure_ne_top _ _)
    exact (Measure.measure_univ_eq_zero.mp hn).le
  obtain ⟨C,hC,hCd,hz⟩ := singular_rows_measurable_carriers hd
  let D (j : ℕ) := C j ∩ p ⁻¹' A j
  refine ⟨⟨D,fun j => (hC j).inter (hp (hA j)),fun _ => inter_subset_right,
    fun i j h => (hCd h).mono inter_subset_left inter_subset_left,ρ,fun j => ⟨⟨hg j,hm j⟩,?_⟩⟩⟩
  rw [show (D j)ᶜ = (C j)ᶜ ∪ (p ⁻¹' A j)ᶜ from compl_inter _ _,← preimage_compl]
  refine measure_union_null (hz j) ?_
  rw [← Measure.map_apply hp (hA j).compl,hm,Measure.restrict_apply (hA j).compl,compl_inter_self,measure_empty]


theorem DisjointLabelRows.trim
    {P : Y → Measure S} {p : S → X} {μ : Measure X} {A B : ℕ → Set X}
    (z : DisjointLabelRows P p μ B) (hp : Measurable p)
    (hA : ∀ j, MeasurableSet (A j))
    (hle : ∀ j, ∀ᵐ x ∂μ, x ∈ A j → x ∈ B j) :
    Nonempty (DisjointLabelRows P p μ A) := by
  let C (j : ℕ) := z.carrier j ∩ p ⁻¹' A j
  let ρ (j : ℕ) := (z.row j).restrict (p ⁻¹' A j)
  refine ⟨⟨C,fun j => (z.carrier_measurable j).inter (hp (hA j)),fun _ => inter_subset_right,
    fun i j hij => (z.disjoint hij).mono inter_subset_left inter_subset_left,ρ,fun j => ?_⟩⟩
  refine ⟨⟨(z.supported j).1.1.mono Measure.restrict_le_self,?_⟩,?_⟩
  · change ((z.row j).restrict (p ⁻¹' A j)).map p = _
    rw [← Measure.restrict_map hp (hA j),(z.supported j).1.2,Measure.restrict_restrict (hA j)]
    apply Measure.restrict_congr_set
    filter_upwards [hle j] with x hx
    exact propext ⟨And.left,fun h => ⟨h,hx h⟩⟩
  · rw [show (C j)ᶜ = (z.carrier j)ᶜ ∪ (p ⁻¹' A j)ᶜ from compl_inter _ _]
    apply measure_union_null (Measure.restrict_le_self.absolutelyContinuous (z.supported j).2)
    rw [Measure.restrict_apply (hp (hA j)).compl,compl_inter_self,measure_empty]

theorem DisjointLabelRows.le_rank
    {P : Y → Measure S} {p : S → X} {μ : Measure X} {A R : ℕ → Set X}
    (z : DisjointLabelRows P p μ A) (hp : Measurable p) (hA : ∀ j, MeasurableSet (A j))
    (hAnti : Antitone A)
    (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) :
    ∀ j, ∀ᵐ x ∂μ, x ∈ A j → x ∈ R (j+1) := by
  classical
  intro j
  let D := A j \ R (j+1)
  have hDm : MeasurableSet D := (hA j).diff (hR (j+1)).1
  have hz : μ D = 0 := by
    by_contra hn
    have hm : RankObservedOn P p μ {C | MeasurableSet C} D (j+1) := by
      refine ⟨D,Subset.rfl,hDm,bot_lt_iff_ne_bot.mpr hn,
        fun k => z.carrier k.val,fun k => z.carrier_measurable k.val,?_,?_⟩
      · intro i k hik
        exact z.disjoint (fun h => hik (Fin.ext h))
      · intro k
        exact ⟨_,(z.supported k.val).localize hp hDm
          (sdiff_subset.trans (hAnti (Nat.le_of_lt_succ k.isLt)))⟩
    have he : D ∩ R (j+1) = ∅ := by ext; simp [D]
    have h := ((hR (j+1)).2 _ hDm).mpr hm
    rw [he,measure_empty] at h
    exact (lt_irrefl _ h)
  apply ae_iff.mpr
  rwa [show {x | ¬(x ∈ A j → x ∈ R (j+1))} = D by ext; simp [D,Set.mem_sdiff]]

theorem recoverableLabels_iff_rank_of_rows
    {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
    {A R : ℕ → Set X}
    (z : DisjointLabelRows P p μ (fun j => R (j+1))) (hp : Measurable p)
    (hP : ∀ y, (P y).map p = μ) (hA : ∀ j, MeasurableSet (A j))
    (hA0 : A 0 = univ) (hAnti : Antitone A)
    (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) :
    Nonempty (RecoverableLabelSplit P p μ A) ↔ ∀ᵐ x ∂μ, ∀ j, x ∈ A j → x ∈ R (j+1) := by
  rw [ae_all_iff]
  constructor
  · rintro ⟨w⟩
    obtain ⟨z⟩ := w.disjointRows hp hA
    exact z.le_rank hp hA hAnti hR
  · intro h
    obtain ⟨w⟩ := z.trim hp hA h
    exact recoverable_of_disjointLabelRows w hp hP hA hA0

/-- The actual arbitrary-measurable-base recoverable-label endpoint.
A j is the measurable j+1 threshold of the requested profile; R n is the
essential rank >= n. Label coordinates are raw countable tagged
measures, with their signed lattice-isometric L1 identification below. -/
theorem recoverableLabels (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ z : DisjointLabelRows P p μ (fun j => R (j+1)),
        MaximalLabelExhausts z (⋃ n, R n \ R (n+1)) ∧
        ∀ (A : ℕ → Set X), (∀ j, MeasurableSet (A j)) → A 0 = univ → Antitone A →
          (Nonempty (RecoverableLabelSplit P p μ A) ↔ ∀ᵐ x ∂μ, ∀ j, x ∈ A j → x ∈ R (j+1)) := by
  obtain ⟨R,hR,hLevel,z,hz⟩ := maximalDisjointLabelRows P hp μ hP hFull
  exact ⟨R,hR,hLevel,z,hz,fun A hA hA0 hAnti =>
    recoverableLabels_iff_rank_of_rows z hp hP hA hA0 hAnti hLevel⟩

/-- Independent identification of the countable tagged measure space
with the literal signed L1 coordinate model, including exact order,
total variation and the signed marginal sum. -/
theorem labelOrderedL1Identification (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X) :
    let z := labelNormalForm μ A
    ∃ e : signedGeneratedBand (labelLaw μ A) ≃ₗ[ℝ] z.signedWeightSubmodule measurable_snd,
      (∀ a b, (e a).1 ≤ (e b).1 ↔ a.1 ≤ b.1) ∧
      (∀ γ, (e.symm γ).1.totalVariation univ = ∑' j, (γ.1 j).totalVariation univ) ∧
      ∀ γ E, MeasurableSet E →
        (e.symm γ).1 (Prod.snd ⁻¹' E) =
          ∑' j, (γ.1 j) E := by
  dsimp only
  let z := labelNormalForm μ A
  let e := z.signedRowLinearEquiv measurable_snd MeasurableSet.univ (fun _ => subset_univ _)
  refine ⟨e,z.signedRowLinearEquiv_order measurable_snd MeasurableSet.univ (fun _ => subset_univ _),
    fun γ => z.packSignedVal_mass measurable_snd γ.1 γ.2,?_⟩
  intro γ E hE
  have h := z.packSignedVal_marginal_apply measurable_snd γ.1 γ.2 hE
  rwa [VectorMeasure.map_apply _ measurable_snd hE] at h

#print axioms recoverable_of_disjointLabelRows
#print axioms RecoverableLabelSplit.disjointRows
#print axioms recoverableLabels_iff_rank_of_rows
#print axioms recoverableLabels
#print axioms labelOrderedL1Identification


noncomputable def profileRank (R : ℕ → Set X) (x : X) : ℕ∞ := by
  classical
  exact if h : ∃ j : ℕ, x ∉ R (j+1) then (Nat.find h : ℕ∞) else ⊤

omit [MeasurableSpace X] in
theorem profileRank_threshold {R : ℕ → Set X} (hR : Antitone R) (x : X) (j : ℕ) :
    ((j+1 : ℕ) : ℕ∞) ≤ profileRank R x ↔ x ∈ R (j+1) := by
  classical
  by_cases h : ∃ m : ℕ, x ∉ R (m+1)
  · rw [profileRank,dite_eq_left h]
    have he : (((j+1 : ℕ) : ℕ∞) ≤ (Nat.find h : ℕ∞)) ↔ j+1 ≤ Nat.find h := by norm_cast
    rw [he]
    constructor
    · intro hh
      by_contra hn
      exact Nat.find_min h (show j < Nat.find h from hh) hn
    · intro hh
      by_contra hn
      have hle : Nat.find h ≤ j := Nat.le_of_lt_succ (lt_of_not_ge hn)
      have hnext : Nat.find h + 1 ≤ j + 1 := Nat.succ_le_succ hle
      exact Nat.find_spec h (hR hnext hh)
  · rw [profileRank,dite_eq_right h]
    simp only [le_top,true_iff]
    by_contra hn
    exact h ⟨j,hn⟩

theorem profileRank_level_measurable {R : ℕ → Set X} (hR : Antitone R)
    (hRm : ∀ j, MeasurableSet (R (j+1))) (j : ℕ) :
    MeasurableSet {x | ((j+1 : ℕ) : ℕ∞) ≤ profileRank R x} := by
  have he : {x | ((j+1 : ℕ) : ℕ∞) ≤ profileRank R x} = R (j+1) := by
    ext x
    exact profileRank_threshold hR x j
  rw [he]
  exact hRm j

private theorem enat_positiveThreshold_iff (u v : ℕ∞) :
    (∀ j : ℕ, ((j+1 : ℕ) : ℕ∞) ≤ u → ((j+1 : ℕ) : ℕ∞) ≤ v) ↔ u ≤ v := by
  rw [← ENat.forall_natCast_le_iff_le]
  constructor
  · intro h n hnu
    cases n with
    | zero => exact bot_le
    | succ j => exact h j hnu
  · exact fun h j => h (j+1)

/-- Exact r ≤ k version of Theorem 11.1.4. The measurability
assumption on a positive N-infinity-valued function is given by its
countable upper threshold sets, generating the profile Borel structure. -/
theorem recoverableLabelProfiles (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∃ z : DisjointLabelRows P p μ (fun j => {x | ((j+1 : ℕ) : ℕ∞) ≤ profileRank R x}),
        MaximalLabelExhausts z (⋃ n, R n \ R (n+1)) ∧
        ∀ r : X → ℕ∞, (∀ x, 1 ≤ r x) →
          (∀ j, MeasurableSet {x | ((j+1 : ℕ) : ℕ∞) ≤ r x}) →
          (Nonempty (RecoverableLabelSplit P p μ (fun j => {x | ((j+1 : ℕ) : ℕ∞) ≤ r x})) ↔
            ∀ᵐ x ∂μ, r x ≤ profileRank R x) := by
  obtain ⟨R,hR,hLv,z,hz,hlabel⟩ := recoverableLabels P hp μ hP hFull
  have he : (fun j : ℕ => {x | ((j+1 : ℕ) : ℕ∞) ≤ profileRank R x}) =
      (fun j => R (j+1)) := by
    funext j
    ext x
    exact profileRank_threshold hR x j
  refine ⟨R,hR,hLv,?_⟩
  rw [he]
  refine ⟨z,hz,fun r hr hrm => ?_⟩
  let A (j : ℕ) := {x | ((j+1 : ℕ) : ℕ∞) ≤ r x}
  have hA0 : A 0 = univ := eq_univ_of_forall hr
  have hAnti : Antitone A := by
    intro i j h x hx
    change ((j+1 : ℕ) : ℕ∞) ≤ r x at hx
    change ((i+1 : ℕ) : ℕ∞) ≤ r x
    exact (show ((i+1 : ℕ) : ℕ∞) ≤ ((j+1 : ℕ) : ℕ∞) by exact_mod_cast Nat.succ_le_succ h).trans hx
  rw [hlabel A hrm hA0 hAnti]
  apply eventually_congr
  filter_upwards [] with x
  rw [← enat_positiveThreshold_iff (r x) (profileRank R x)]
  exact forall_congr' (fun j => imp_congr_right (fun _ => (profileRank_threshold hR x j).symm))

#print axioms profileRank_threshold
#print axioms recoverableLabelProfiles

end InvariantsAndUniversality.MeasureGeometry
