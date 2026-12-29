import RR.Transport
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Finset
open scoped Classical
namespace RR.Transport

/-- Finite positive witnesses in the enumeration topology. -/
def Positive (U : Set Record) : Prop :=
  ∀ x ∈ U, ∃ d : Finset ℕ, (d : Set ℕ) ⊆ x ∧ ∀ y : Record, (d : Set ℕ) ⊆ y → y ∈ U

theorem Positive.up {U : Set Record} (h : Positive U) {x y : Record}
    (le : x ⊆ y) (hx : x ∈ U) : y ∈ U := by
  obtain ⟨d,hd,hw⟩ := h x hx
  exact hw y (hd.trans le)

theorem finite_witness {J : Type} {P : J → Record → Prop} (e : Finset J)
    (h : ∀ i, Positive {x | P i x}) (x : Record) (hx : ∀ i ∈ e, P i x) :
    ∃ d : Finset ℕ, (d : Set ℕ) ⊆ x ∧
      ∀ y : Record, (d : Set ℕ) ⊆ y → ∀ i ∈ e, P i y := by
  induction e using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨d,hd,hw⟩ := h a x (hx a (by simp))
    obtain ⟨b,hb,hv⟩ := ih fun i hi => hx i (mem_insert_of_mem hi)
    refine ⟨d ∪ b, by simpa using Set.union_subset hd hb, ?_⟩
    intro y hy i hi
    rw [coe_union, Set.union_subset_iff] at hy
    rcases mem_insert.mp hi with rfl|hi
    · exact hw y hy.1
    · exact hv y hy.2 i hi

variable {I : Type} [Fintype I] {L : Record → I → Record}
def Readable (L : Record → I → Record) := ∀ i k, Positive {x | k ∈ L x i}

theorem threshold_positive (h : Readable L) (m j k : ℕ) :
    Positive {x | k ∈ threshold m j (L x)} := by
  intro x hx
  let e := univ.filter (fun i => k ∈ L x i)
  obtain ⟨d,hd,hw⟩ := finite_witness (P := fun i y => k ∈ L y i) e (fun i => h i k)
    x (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨d,hd,fun y hy => ?_⟩
  have sub : e ⊆ univ.filter (fun i => k ∈ L y i) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, hw y hy i hi⟩
  have lt : 5*m+j < e.card := hx
  exact lt_of_lt_of_le lt (card_le_card sub)

def event (L : Record → I → Record) (m : ℕ) (U : Set Record) (j : ℕ) : Set Record :=
  {x | threshold m j (L x) ∈ U}

theorem event_positive (h : Readable L) (m j : ℕ) {U : Set Record} (p : Positive U) :
    Positive (event L m U j) := by
  intro x hx
  obtain ⟨e,he,hw⟩ := p _ hx
  obtain ⟨d,hd,ht⟩ := finite_witness (P := fun k y => k ∈ threshold m j (L y))
    e (threshold_positive h m j) x (fun _ hk => he hk)
  exact ⟨d,hd,fun y hy => hw _ (fun k hk => ht y hy k hk)⟩

/-- Off a single threshold cell the event is constant as a function of
one child. This uses the same choice of j for every k. -/
theorem shared_order (m : ℕ) {U : Set Record} (p : Positive U) (i : I)
    (fixed : ∀ x y a, a ≠ i → L x a = L y a) {j k : ℕ} (lt : j < k)
    (x y : Record) (hx : x ∈ event L m U k) : y ∈ event L m U j := by
  apply p.up (x := threshold m k (L x)) (y := threshold m j (L y)) _ hx
  intro n hn
  change 5*m+k < votes (L x) n at hn
  change 5*m+j < votes (L y) n
  have := votes_one i (fixed x y) n
  omega

variable [MeasurableSpace Record] {μ ν : Measure Record} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/-- Unnormalized form. Divide by m to get the exact factor 8/d. -/
theorem shared_law (m : ℕ) {U : Set Record} (p : Positive U) (i : I)
    (fixed : ∀ x y a, a ≠ i → L x a = L y a) (h : Readable L)
    {δ : ℝ} (pos : 0 ≤ δ) (bd : ∀ V, Positive V → |μ.real V - ν.real V| ≤ δ) :
    |(∑ j ∈ range m, μ.real (event L m U j)) -
      (∑ j ∈ range m, ν.real (event L m U j))| ≤ δ := by
  rw [← sum_sub_distrib]
  by_cases e : ∃ j ∈ range m, ∃ x y, x ∈ event L m U j ∧ y ∉ event L m U j
  · obtain ⟨j,hj,x,y,hx,hy⟩ := e
    rw [sum_eq_single_of_mem j hj]
    · exact bd _ (event_positive h m j p)
    intro k _ hk
    rcases lt_or_gt_of_ne hk with lt|lt
    · have he : event L m U k = Set.univ :=
        Set.eq_univ_of_forall fun z => shared_order m p i fixed lt x z hx
      simp [he, Measure.real]
    · have he : event L m U k = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hy (shared_order m p i fixed lt z y hz)
      simp [he]
  · rw [sum_eq_zero, abs_zero]
    · exact pos
    intro j hj
    rcases (event L m U j).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    · have he : event L m U j = Set.univ := Set.eq_univ_of_forall fun y =>
        Classical.byContradiction fun hy => e ⟨j,hj,x,y,hx,hy⟩
      simp [he, Measure.real]

end RR.Transport
