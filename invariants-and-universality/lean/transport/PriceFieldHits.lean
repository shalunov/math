module

public import CompactGridBracket
public import PriceFieldFinite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Borel occupancy bits for varying compact levels on a fixed metric grid. -/

public section
open scoped BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y T I J : Type*}

/-- A set given as a countable union of closed sets (not necessarily increasing). -/
@[expose] def HasClosedExhaustion [TopologicalSpace X] (U : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n

theorem closedExhaustion_of_isClosed [TopologicalSpace X] {U : Set X} (hU : IsClosed U) :
    HasClosedExhaustion U := ⟨fun _ => U, fun _ => hU, by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨0, hx⟩, fun hx => (mem_iUnion.mp hx).elim (fun _ h => h)⟩⟩

theorem closedExhaustion_union [TopologicalSpace X] {U V : Set X}
    (hU : HasClosedExhaustion U) (hV : HasClosedExhaustion V) :
    HasClosedExhaustion (U ∪ V) := by
  obtain ⟨F, hF, rfl⟩ := hU
  obtain ⟨G, hG, rfl⟩ := hV
  refine ⟨fun n => F n ∪ G n, (fun n => (hF n).union (hG n)), ?_⟩
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  · rintro ⟨n, hn | hn⟩
    · exact Or.inl ⟨n, hn⟩
    · exact Or.inr ⟨n, hn⟩

theorem closedExhaustion_inter_closed [TopologicalSpace X] {U V : Set X}
    (hU : HasClosedExhaustion U) (hV : IsClosed V) : HasClosedExhaustion (U ∩ V) := by
  obtain ⟨F, hF, rfl⟩ := hU
  exact ⟨fun n => F n ∩ V, (fun n => (hF n).inter hV), by rw [iUnion_inter]⟩

theorem closedExhaustion_of_isOpen [PseudoMetricSpace X] {U : Set X} (hU : IsOpen U) :
    HasClosedExhaustion U := by
  let δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hsub : Set.range δ ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact hδ n
  have hcof (a : ℝ) (ha : 0 < a) : (Set.range δ ∩ Ioc 0 a).Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    exact ⟨δ n, mem_range_self n, hδ n, hn.le⟩
  have h := Metric.closure_eq_iInter_thickening' Uᶜ (Set.range δ) hsub hcof
  rw [hU.isClosed_compl.closure_eq, Set.biInter_range] at h
  refine ⟨fun n => (Metric.thickening (δ n) Uᶜ)ᶜ, (fun _ => Metric.isOpen_thickening.isClosed_compl), ?_⟩
  have h' := congrArg Set.compl h
  change Uᶜᶜ = (⋂ n, Metric.thickening (δ n) Uᶜ)ᶜ at h'
  simpa only [compl_compl, compl_iInter] using h'

/-- A finite first-open-cover selector has fibers that are countable unions
of closed sets. This strengthens merely knowing that the fibers are Borel. -/
theorem exists_closedExhaustion_selector_of_finite_open_cover [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace I] [Nonempty I]
    (U : I → Set X) (hU : ∀ i, IsOpen (U i)) (s : Finset I) :
    ∃ q : X → I, Measurable q ∧
    (∀ x : X, (∃ i ∈ s, x ∈ U i) → q x ∈ s ∧ x ∈ U (q x)) ∧
    ∀ i, HasClosedExhaustion {x | q x = i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      let i₀ := Classical.choice ‹Nonempty I›
      refine ⟨fun _ => i₀, measurable_const,
        fun _ ⟨_, hi, _⟩ => (Finset.notMem_empty _ hi).elim, ?_⟩
      intro i
      by_cases hi : i₀ = i
      · simpa only [hi, Set.ofPred_true] using (closedExhaustion_of_isClosed (X := X) isClosed_univ)
      · simpa only [hi, Set.ofPred_false] using (closedExhaustion_of_isClosed (X := X) isClosed_empty)
  | @insert i s hi ih =>
      obtain ⟨q, hq, hq', hcell⟩ := ih
      let Q : X → I := fun x => if x ∈ U i then i else q x
      refine ⟨Q, Measurable.ite (hU i).measurableSet measurable_const hq, ?_, ?_⟩
      · intro x hx
        by_cases h : x ∈ U i
        · simp [Q, h]
        · obtain ⟨j, hj, hjx⟩ := hx
          have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (fun he => h (he ▸ hjx))
          have hgood := hq' x ⟨j, hjs, hjx⟩
          exact ⟨by simpa [Q, h] using Finset.mem_insert_of_mem hgood.1,
            by simpa [Q, h] using hgood.2⟩
      · intro j
        have hc := closedExhaustion_inter_closed (hcell j) (hU i).isClosed_compl
        by_cases hij : i = j
        · subst j
          convert closedExhaustion_union (closedExhaustion_of_isOpen (hU i)) hc using 1
          ext x
          change (if x ∈ U i then i else q x) = i ↔ x ∈ U i ∨ q x = i ∧ x ∉ U i
          by_cases hx : x ∈ U i
          · rw [ite_eq_left hx]
            simp [hx]
          · rw [ite_eq_right hx]
            simp [hx]
        · convert hc using 1
          ext x
          change (if x ∈ U i then i else q x) = j ↔ q x = j ∧ x ∉ U i
          by_cases hx : x ∈ U i
          · rw [ite_eq_left hx]
            simp [hx, hij]
          · rw [ite_eq_right hx]
            simp [hx]

/-- Uniform finite quantization with the additional closed-exhaustion
property needed to measure actual compact/cell incidence. -/
theorem exists_closedExhaustion_quantizer [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset X, ∃ q : X → ↥s, Measurable q ∧ (∀ x, dist x (q x : X) < ε) ∧
      ∀ i, HasClosedExhaustion (fiber q i) := by
  classical
  obtain ⟨C, _, hC, hcover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).finite_cover_balls hε
  let s : Finset X := hC.toFinset
  obtain ⟨q, hq, hgood, hcell⟩ :=
    exists_closedExhaustion_selector_of_finite_open_cover (fun c : X => Metric.ball c ε)
      (fun _ => Metric.isOpen_ball) s
  have hz (x : X) : ∃ c ∈ s, x ∈ Metric.ball c ε := by
    have hx : x ∈ ⋃ y ∈ C, Metric.ball y ε := hcover (mem_univ x)
    obtain ⟨y, hy⟩ := mem_iUnion.mp hx
    obtain ⟨hyC, hy'⟩ := mem_iUnion.mp hy
    exact ⟨y, by simpa [s] using hyC, hy'⟩
  let Q : X → ↥s := fun x => ⟨q x, (hgood x (hz x)).1⟩
  refine ⟨s, Q, hq.subtype_mk, fun x => (hgood x (hz x)).2, ?_⟩
  intro i
  convert hcell (i : X) using 1
  ext x
  exact Subtype.ext_iff

/-- For upper-measurable set-valued data, incidence with a closed-exhaustible
fixed pair cell is measurable. The parameter test is the upper Vietoris
one: containment in each fixed open set is measurable. No projection
of an arbitrary Borel graph is asserted. -/
theorem measurableSet_cellHits_of_upper_tests
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace T]
    (K : T → Set (X × Y))
    (hK : ∀ U : Set (X × Y), IsOpen U → MeasurableSet {t | K t ⊆ U})
    (a : X → I) (b : Y → J) (i : I) (j : J)
    (hi : HasClosedExhaustion (fiber a i)) (hj : HasClosedExhaustion (fiber b j)) :
    MeasurableSet {t | cellHits a b (K t) i j} := by
  obtain ⟨F, hF, hFi⟩ := hi
  obtain ⟨G, hG, hGj⟩ := hj
  have hEq : {t | cellHits a b (K t) i j} =
      ⋃ n : ℕ, ⋃ m : ℕ, {t | K t ⊆ (F n ×ˢ G m)ᶜ}ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_compl_iff, Set.not_subset]
    constructor
    · rintro ⟨z, hz, hi', hj'⟩
      have hxi : z.1 ∈ fiber a i := hi'
      have hxj : z.2 ∈ fiber b j := hj'
      rw [hFi] at hxi
      rw [hGj] at hxj
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxi
      obtain ⟨m, hm⟩ := mem_iUnion.mp hxj
      exact ⟨n, m, z, hz, by simpa only [mem_compl_iff, not_not] using (show z ∈ F n ×ˢ G m from And.intro hn hm)⟩
    · rintro ⟨n, m, z, hz, hnm⟩
      have hn' : z ∈ F n ×ˢ G m := by simpa only [mem_compl_iff, not_not] using hnm
      have hxi : z.1 ∈ fiber a i := hFi ▸ mem_iUnion.mpr ⟨n, hn'.1⟩
      have hxj : z.2 ∈ fiber b j := hGj ▸ mem_iUnion.mpr ⟨m, hn'.2⟩
      exact ⟨z, hz, hxi, hxj⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
    (hK _ ((hF n).prod (hG m)).isOpen_compl).compl

end InvariantsUniversality.Transport.FiniteObservable

