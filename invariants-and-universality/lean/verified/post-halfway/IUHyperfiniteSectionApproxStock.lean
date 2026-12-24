import IUCantorBoundaryBlocksStock
import Mathlib.MeasureTheory.Measure.Prod

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory MeasurableSpace
open scoped ENNReal Topology

universe u v

set_option maxHeartbeats 75000

def sec {X : Type u} {Y : Type v} (S : Set (X × Y)) (x : X) : Set Y :=
  Prod.mk x ⁻¹' S

structure Approx {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] (μ : Measure Y) (S : Set (X × Y)) (ε : ℝ≥0∞) where
  low : Set (X × Y)
  high : Set (X × Y)
  lowM : MeasurableSet low
  highM : MeasurableSet high
  low_le : low ⊆ S
  le_high : S ⊆ high
  low_closed : ∀ x, IsClosed (sec low x)
  high_open : ∀ x, IsOpen (sec high x)
  low_loss : ∀ x, μ (sec S x \ sec low x) < ε
  high_loss : ∀ x, μ (sec high x \ sec S x) < ε

section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ]
  {ε : ℝ≥0∞}

noncomputable def Approx.compl {S : Set (X × Y)} (a : Approx μ S ε) : Approx μ Sᶜ ε where
  low := a.highᶜ
  high := a.lowᶜ
  lowM := a.highM.compl
  highM := a.lowM.compl
  low_le := compl_subset_compl.mpr a.le_high
  le_high := compl_subset_compl.mpr a.low_le
  low_closed := fun x => (a.high_open x).isClosed_compl
  high_open := fun x => (a.low_closed x).isOpen_compl
  low_loss := fun x => by
    simpa only [sec, preimage_compl, compl_sdiff_compl] using a.high_loss x
  high_loss := fun x => by
    simpa only [sec, preimage_compl, compl_sdiff_compl] using a.low_loss x

noncomputable def Approx.empty (hε : 0 < ε) : Approx (X := X) μ ∅ ε where
  low := ∅
  high := ∅
  lowM := MeasurableSet.empty
  highM := MeasurableSet.empty
  low_le := Subset.rfl
  le_high := Subset.rfl
  low_closed := fun x => by simp [sec]
  high_open := fun x => by simp [sec]
  low_loss := fun x => by simpa [sec] using hε
  high_loss := fun x => by simpa [sec] using hε

theorem Approx.of_rectangle [Measure.OuterRegular μ] [Measure.InnerRegularCompactLTTop μ]
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B)
    (hε : 0 < ε) : Nonempty (Approx μ (A ×ˢ B) ε) := by
  classical
  obtain ⟨K,hKB,hK,hKl⟩ := hB.exists_isCompact_sdiff_lt
    (μ := μ) (measure_ne_top μ B) hε.ne'
  obtain ⟨U,hBU,hU,_,hUl⟩ := hB.exists_isOpen_sdiff_lt
    (μ := μ) (measure_ne_top μ B) hε.ne'
  refine ⟨⟨A ×ˢ K,A ×ˢ U,hA.prod hK.isClosed.measurableSet,
    hA.prod hU.measurableSet,prod_mono_right hKB,prod_mono_right hBU,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases hx : x ∈ A <;> simp [sec, hx, hK.isClosed]
  · intro x
    by_cases hx : x ∈ A <;> simp [sec, hx, hU]
  · intro x
    by_cases hx : x ∈ A <;> simp [sec, hx, hKl, hε]
  · intro x
    by_cases hx : x ∈ A <;> simp [sec, hx, hUl, hε]

omit [T2Space Y] [BorelSpace Y] in
theorem Approx.iUnion {S : ℕ → Set (X × Y)} (hS : ∀ n, MeasurableSet (S n))
    (ha : ∀ n (δ : ℝ≥0∞), 0 < δ → Nonempty (Approx μ (S n) δ))
    (hε : 0 < ε) : Nonempty (Approx μ (⋃ n, S n) ε) := by
  classical
  obtain ⟨δ,hδ,hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hsum : δ 0 + ∑' i, δ (i + 1) < ε := by
    rwa [← tsum_eq_zero_add' ENNReal.summable]
  have hst : (∑' i, δ (i + 1)) < ε := by
    exact le_add_self.trans_lt hsum
  let a (n : ℕ) := Classical.choice (ha n (δ (n + 1)) (hδ (n + 1)))
  let F (n : ℕ) := ⋃ i < n, S i
  let D (n : ℕ) := (⋃ i, S i) \ F n
  have hmF (n : ℕ) : MeasurableSet (F n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun (_ : i < n) => hS i
  have hmD (n : ℕ) : MeasurableSet (D n) := (MeasurableSet.iUnion hS).diff (hmF n)
  have hD {x : X} (n m : ℕ) (h : n ≤ m) : sec (D m) x ⊆ sec (D n) x := by
    intro y hy
    refine ⟨hy.1, fun hz => hy.2 ?_⟩
    have e : (x,y) ∈ ⋃ i < n, S i := hz
    simp only [mem_iUnion, exists_prop] at e
    obtain ⟨i,hi,hiy⟩ := e
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi.trans_le h,hiy⟩⟩
  have hD0 (x : X) : ⋂ n, sec (D n) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have h0 : y ∈ sec (D 0) x := mem_iInter.mp hy 0
    obtain ⟨i,hi⟩ := mem_iUnion.mp h0.1
    have hh := mem_iInter.mp hy (i+1)
    exact hh.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Nat.lt_succ_self _,hi⟩⟩)
  have hex (x : X) : ∃ n, μ (sec (D n) x) < δ 0 := by
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurable_prodMk_left (x := x) (hmD n)).nullMeasurableSet)
      (fun n m h => hD n m h) ⟨0,measure_ne_top _ _⟩
    change Tendsto (fun n => μ (sec (D n) x)) atTop (𝓝 (μ (⋂ n, sec (D n) x))) at hlim
    rw [hD0, measure_empty] at hlim
    exact ((tendsto_order.mp hlim).2 _ (hδ 0)).exists
  let N (x : X) : ℕ := Nat.find (hex x)
  have hNm : Measurable N := measurable_find hex fun n =>
    measurableSet_lt (measurable_measure_prodMk_left (hmD n)) measurable_const
  let K : Set (X × Y) := {p | ∃ i < N p.1, p ∈ (a i).low}
  let U : Set (X × Y) := ⋃ i, (a i).high
  have hmK : MeasurableSet K := by
    have hK : K = ⋃ i, ((fun p : X × Y => N p.1) ⁻¹' Set.Ioi i) ∩ (a i).low := by
      ext p
      simp [K]
    rw [hK]
    exact MeasurableSet.iUnion fun i => ((hNm.comp measurable_fst) measurableSet_Ioi).inter (a i).lowM
  refine ⟨⟨K,U,hmK,MeasurableSet.iUnion fun i => (a i).highM,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := hp
    exact mem_iUnion.mpr ⟨i,(a i).low_le hi⟩
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨i,(a i).le_high hi⟩
  · intro x
    have he : sec K x = ⋃ i ∈ Finset.range (N x), sec (a i).low x := by
      ext y
      simp [sec,K,Finset.mem_range]
    rw [he]
    exact (Finset.range (N x)).finite_toSet.isClosed_biUnion fun i _ => (a i).low_closed x
  · intro x
    simpa [sec,U,preimage_iUnion] using isOpen_iUnion (fun i => (a i).high_open x)
  · intro x
    have hsub : sec (⋃ i, S i) x \ sec K x ⊆ sec (D (N x)) x ∪
        ⋃ i, sec (S i) x \ sec (a i).low x := by
      intro y hy
      by_cases h : y ∈ sec (D (N x)) x
      · exact Or.inl h
      right
      have hf : y ∈ sec (F (N x)) x := by
        by_contra hf
        exact h ⟨hy.1,hf⟩
      change (x,y) ∈ ⋃ i < N x, S i at hf
      simp only [mem_iUnion,exists_prop] at hf
      obtain ⟨i,hi,hm⟩ := hf
      exact mem_iUnion.mpr ⟨i,hm,fun hz => hy.2 ⟨i,hi,hz⟩⟩
    calc
      μ _ ≤ μ (sec (D (N x)) x ∪ ⋃ i, sec (S i) x \ sec (a i).low x) := measure_mono hsub
      _ ≤ μ (sec (D (N x)) x) + ∑' i, μ (sec (S i) x \ sec (a i).low x) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)
      _ ≤ δ 0 + ∑' i, δ (i+1) := add_le_add (Nat.find_spec (hex x)).le
        (ENNReal.tsum_le_tsum fun i => ((a i).low_loss x).le)
      _ < ε := hsum
  · intro x
    have hsub : sec U x \ sec (⋃ i, S i) x ⊆ ⋃ i, sec (a i).high x \ sec (S i) x := by
      intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy.1
      exact mem_iUnion.mpr ⟨i,hi,fun hz => hy.2 (mem_iUnion.mpr ⟨i,hz⟩)⟩
    exact ((measure_mono hsub).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun i => ((a i).high_loss x).le))).trans_lt hst

theorem borel_section_approx [Measure.OuterRegular μ] [Measure.InnerRegularCompactLTTop μ]
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∀ ε : ℝ≥0∞, 0 < ε → Nonempty (Approx μ S ε) := by
  induction S, hS using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => exact fun _ hε => ⟨Approx.empty hε⟩
  | basic S hS =>
      obtain ⟨A,hA,B,hB,rfl⟩ := hS
      exact fun _ hε => Approx.of_rectangle hA hB hε
  | compl S _ ih => exact fun ε hε => (ih ε hε).map Approx.compl
  | iUnion S _ hS ih => exact fun _ hε => Approx.iUnion hS ih hε

set_option maxHeartbeats 400000 in
/-- The section need not be determined by any equivalence class of its input. -/
theorem exists_borel_positive_closed_subsections
    [Measure.OuterRegular μ] [Measure.InnerRegularCompactLTTop μ]
    {S : Set (X × Y)} (hS : MeasurableSet S) (hpos : ∀ x, 0 < μ (sec S x)) :
    ∃ K : Set (X × Y), MeasurableSet K ∧ K ⊆ S ∧
      (∀ x, IsClosed (sec K x)) ∧ (∀ x, 0 < μ (sec K x)) := by
  classical
  let δ (n : ℕ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hex (x : X) : ∃ n, δ n < μ (sec S x) := by
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (hpos x).ne'
    exact ⟨n,(ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans_lt hn⟩
  let a (n : ℕ) := Classical.choice (borel_section_approx (μ := μ) hS (δ n) (hδ n))
  let N (x : X) := Nat.find (hex x)
  have hNm : Measurable N := measurable_find hex fun n =>
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hS)
  let K : Set (X × Y) := {p | p ∈ (a (N p.1)).low}
  have hK : K = ⋃ n, ((fun p : X × Y => N p.1) ⁻¹' {n}) ∩ (a n).low := by
    ext p
    simp only [K,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨N p.1,rfl,h⟩,fun ⟨_,e,h⟩ => e.symm ▸ h⟩
  have hmK : MeasurableSet K := by
    rw [hK]
    exact MeasurableSet.iUnion fun n =>
      ((hNm.comp measurable_fst) (measurableSet_singleton n)).inter (a n).lowM
  refine ⟨K, hmK,
      fun p hp => (a (N p.1)).low_le hp, fun x => (a (N x)).low_closed x, ?_⟩
  intro x
  have he : sec K x = sec (a (N x)).low x := rfl
  rw [he]
  by_contra hn
  have hz : μ (sec (a (N x)).low x) = 0 := le_antisymm (le_of_not_gt hn) bot_le
  have hsub : sec S x ⊆ (sec S x \ sec (a (N x)).low x) ∪ sec (a (N x)).low x := by
    intro y hy
    by_cases h : y ∈ sec (a (N x)).low x
    · exact Or.inr h
    · exact Or.inl ⟨hy,h⟩
  have hs := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  rw [hz,add_zero] at hs
  exact (not_lt_of_ge hs) (((a (N x)).low_loss x).trans (Nat.find_spec (hex x)))

#print axioms borel_section_approx
#print axioms exists_borel_positive_closed_subsections

end
end InvariantsUniversality.HyperfiniteFlips
