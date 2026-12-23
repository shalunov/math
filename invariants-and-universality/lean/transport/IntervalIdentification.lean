module

public import CompactAttainment
public import QuotaRationalHall
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.Composition.Lemmas





public section

namespace InvariantsUniversality.Transport.Intervals

open Set

variable {I X : Type*} [LinearOrder X]

open Classical in
/-- Greedy coloring of a finite family of closed intervals, including
copies with identical endpoints. The palette has the size of the largest
point overlap, and the theorem allows arbitrary finite subfamilies. -/
theorem exists_disjoint_color_classes (l r : I → X) (hlr : ∀ i, l i ≤ r i)
    (s : Finset I) (m : ℕ) (hm : ∀ x : X,
      (s.filter fun i => x ∈ Set.Icc (l i) (r i)).card ≤ m) :
    ∃ c : I → ℕ, (∀ i ∈ s, c i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j →
        Disjoint (Set.Icc (l i) (r i)) (Set.Icc (l j) (r j)) := by
  classical
  revert hm
  induction s using Finset.induction_on_max_value l with
  | empty => simp
  | insert a s ha hmax ih =>
    intro hm
    let u := s.filter fun i => l a ∈ Set.Icc (l i) (r i)
    have hu : insert a u = (insert a s).filter
        (fun i => l a ∈ Set.Icc (l i) (r i)) := by
      ext i
      by_cases hi : i = a
      · subst i
        simp [hlr a]
      · simp [u, hi]
    have hanu : a ∉ u := fun h => ha (Finset.mem_filter.mp h).1
    have hlu : u.card < m := by
      have hc := hm (l a)
      rw [← hu, Finset.card_insert_of_notMem hanu] at hc
      exact Nat.lt_of_succ_le hc
    have hsm (x : X) : (s.filter fun i => x ∈ Set.Icc (l i) (r i)).card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))).trans (hm x)
    obtain ⟨f, hf, hproper⟩ := ih hsm
    have hfree : (u.image f).card < (Finset.range m).card := by
      rw [Finset.card_range]
      exact Finset.card_image_le.trans_lt hlu
    obtain ⟨o, ho, hon⟩ := Finset.exists_mem_notMem_of_card_lt_card hfree
    refine ⟨fun i => if i = a then o else f i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hie | hi
      · subst i
        simpa using Finset.mem_range.mp ho
      · have hia : i ≠ a := fun e => ha (e ▸ hi)
        simpa [hia] using hf i hi
    · have hd (i : I) (hi : i ∈ s) (heq : f i = o) :
          Disjoint (Set.Icc (l i) (r i)) (Set.Icc (l a) (r a)) := by
        apply Set.disjoint_left.mpr
        intro x hxi hxa
        have hx : l a ∈ Set.Icc (l i) (r i) :=
          ⟨hmax i hi, hxa.1.trans hxi.2⟩
        exact hon (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, heq⟩)
      intro i hi j hj hij hcol
      rcases Finset.mem_insert.mp hi with hie | hi
      · subst i
        have hja : j ≠ a := Ne.symm hij
        have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hja
        exact (hd j hjs (by simpa [hja] using hcol.symm)).symm
      · have hia : i ≠ a := fun e => ha (e ▸ hi)
        rcases Finset.mem_insert.mp hj with hje | hj
        · subst j
          exact hd i hi (by simpa [hia] using hcol)
        · have hja : j ≠ a := fun e => ha (e ▸ hj)
          exact hproper i hi j hj hij (by simpa [hia, hja] using hcol)

end InvariantsUniversality.Transport.Intervals


public section

namespace InvariantsUniversality.Transport.Intervals

open Set
open scoped BigOperators

variable {I X R : Type*} [LinearOrder X] [Nonempty X] [Fintype I]
    [AddCommMonoid R] [One R] [Preorder R]

omit [One R] in
private theorem finite_sum_mono {A : Type*} (s : Finset A) (f g : A → R)
    (hadd : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact hadd (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- For integer multiplicities the finite disjoint quota test is exactly
what is needed to bound the quota price by that of one actual point. -/
theorem weighted_interval_quota_has_point (l r : I → X) (hlr : ∀ i, l i ≤ r i)
    (a : I → ℕ) (d : I → R)
    (hadd : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hd : ∀ s : Finset I, (↑s : Set I).PairwiseDisjoint (fun i => Set.Icc (l i) (r i)) →
      (∑ i ∈ s, d i) ≤ 1) :
    ∃ x : X, (∑ i, a i • d i) ≤
      ∑ i, a i • (if x ∈ Set.Icc (l i) (r i) then (1 : R) else 0) := by
  classical
  let J := Sigma (fun i : I => Fin (a i))
  let n : X → ℕ := fun x =>
    (Finset.univ.filter (fun j : J => x ∈ Set.Icc (l j.1) (r j.1))).card
  have hn : BddAbove (Set.range n) := ⟨Fintype.card J, by
    rintro _ ⟨x, rfl⟩
    exact Finset.card_le_univ _⟩
  let m := sSup (Set.range n)
  obtain ⟨x, hx⟩ := Nat.sSup_mem (Set.range_nonempty n) hn
  obtain ⟨c, hcm, hc⟩ := exists_disjoint_color_classes
    (fun j : J => l j.1) (fun j : J => r j.1) (fun j => hlr j.1) Finset.univ m
    (fun y => le_csSup hn (Set.mem_range_self y))
  let t (k : ℕ) := Finset.univ.filter fun j : J => c j = k
  have hcolor (k : ℕ) : (∑ j ∈ t k, d j.1) ≤ 1 := by
    have hdis {i j : J} (hi : i ∈ t k) (hj : j ∈ t k) (hne : i ≠ j) :
        Disjoint (Set.Icc (l i.1) (r i.1)) (Set.Icc (l j.1) (r j.1)) :=
      hc i (Finset.mem_univ _) j (Finset.mem_univ _) hne
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have hinj : Set.InjOn (fun j : J => j.1) ↑(t k) := by
      intro i hi j hj hij
      by_contra h
      have hdisj := hdis hi hj h
      have hl : l i.1 ∈ Set.Icc (l i.1) (r i.1) := ⟨le_rfl, hlr _⟩
      change i.1 = j.1 at hij
      exact Set.disjoint_left.mp hdisj hl (by rw [← hij]; exact hl)
    rw [← Finset.sum_image hinj]
    apply hd
    rintro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    exact hdis hi' hj' (fun e => hij (congrArg Sigma.fst e))
  have hsum : (∑ j : J, d j.1) ≤ m • (1 : R) := calc
    _ = ∑ k ∈ Finset.range m, ∑ j ∈ t k, d j.1 := by
      exact (Finset.sum_fiberwise_of_maps_to
        (fun j hj => Finset.mem_range.mpr (hcm j hj)) (fun j : J => d j.1)).symm
    _ ≤ ∑ _k ∈ Finset.range m, (1 : R) := finite_sum_mono _ _ _ hadd (fun k _ => hcolor k)
    _ = m • (1 : R) := by simp
  have hnreal : m • (1 : R) =
      ∑ j : J, (if x ∈ Set.Icc (l j.1) (r j.1) then 1 else 0 : R) := by
    change n x = m at hx
    rw [← hx]
    change ((Finset.univ.filter (fun j : J => x ∈ Set.Icc (l j.1) (r j.1))).card) • (1 : R) = _
    rw [← Finset.sum_filter, Finset.sum_const]
  refine ⟨x, ?_⟩
  rw [hnreal] at hsum
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at hsum
  change (∑ i : I, ∑ _ : Fin (a i), d i) ≤
    ∑ i : I, ∑ _ : Fin (a i), (if x ∈ Set.Icc (l i) (r i) then (1 : R) else 0) at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum

end InvariantsUniversality.Transport.Intervals


public section

open Set
namespace InvariantsUniversality.Transport.Intervals

/-- A tagged interval has ordered endpoints; tags may be rational even
when the points lie in the compactified real line. -/
abbrev IntervalTag (A : Type*) [LE A] := {z : A × A // z.1 ≤ z.2}

def IntervalTag.read {A X : Type*} [LE A] [Preorder X]
    (e : A → X) (t : IntervalTag A) : Set X := Set.Icc (e t.val.1) (e t.val.2)

private def IntervalTag.hull {A : Type*} [LinearOrder A]
    (i j : IntervalTag A) : IntervalTag A :=
  ⟨(min i.val.1 j.val.1,max i.val.2 j.val.2),
    (min_le_left _ _).trans (i.property.trans (le_max_left _ _))⟩

/-- Merge intersecting finite closed intervals until they are disjoint,
using unchanged endpoint tags. Every original interval lies in a
single merged interval, including singleton originals. -/
theorem exists_disjoint_merged_cover {A X : Type*} [LinearOrder A] [LinearOrder X]
    (e : A → X) (he : Monotone e) (s : Finset (IntervalTag A)) :
    ∃ t : Finset (IntervalTag A),
      (↑t : Set (IntervalTag A)).PairwiseDisjoint (IntervalTag.read e) ∧
      ({x | ∃ j ∈ t, x ∈ IntervalTag.read e j} : Set X) =
        {x | ∃ i ∈ s, x ∈ IntervalTag.read e i} ∧
      ∀ i ∈ s, ∃ j ∈ t, IntervalTag.read e i ⊆ IntervalTag.read e j := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hs : (↑s : Set (IntervalTag A)).PairwiseDisjoint (IntervalTag.read e)
    · exact ⟨s,hs,rfl,fun i hi => ⟨i,hi,Subset.rfl⟩⟩
    · have hbad : ∃ i, ∃ _ : i ∈ s, ∃ j, ∃ _ : j ∈ s, ∃ _ : i ≠ j,
          ¬Disjoint (IntervalTag.read e i) (IntervalTag.read e j) := by
        simpa only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall,
          not_imp, Function.onFun] using hs
      obtain ⟨i,hi,j,hj,hij,hnd⟩ := hbad
      obtain ⟨x,hix,hjx⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnd
      let k := IntervalTag.hull i j
      have hk : IntervalTag.read e i ∪ IntervalTag.read e j = IntervalTag.read e k := by
        change Set.Icc _ _ ∪ Set.Icc _ _ =
          Set.Icc (e (min i.val.1 j.val.1)) (e (max i.val.2 j.val.2))
        rw [he.map_min, he.map_max]
        exact Set.Icc_union_Icc' (hjx.1.trans hix.2) (hix.1.trans hjx.2)
      let u := insert k ((s.erase i).erase j)
      have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
      have hu : u.card < n := by
        have hle : u.card ≤ ((s.erase i).erase j).card + 1 := Finset.card_insert_le _ _
        rw [Finset.card_erase_add_one hj'] at hle
        exact hle.trans_lt (hn ▸ Finset.card_erase_lt_of_mem hi)
      have hm (o : IntervalTag A) (ho : o ∈ s) :
          ∃ q ∈ u, IntervalTag.read e o ⊆ IntervalTag.read e q := by
        by_cases hoi : o = i
        · subst o
          exact ⟨k,Finset.mem_insert_self _ _,hk ▸ Set.subset_union_left⟩
        by_cases hoj : o = j
        · subst o
          exact ⟨k,Finset.mem_insert_self _ _,hk ▸ Set.subset_union_right⟩
        exact ⟨o,Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hoj,Finset.mem_erase.mpr ⟨hoi,ho⟩⟩),Subset.rfl⟩
      have heq : ({x | ∃ q ∈ u, x ∈ IntervalTag.read e q} : Set X) =
          {x | ∃ o ∈ s, x ∈ IntervalTag.read e o} := by
        ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q,hq,hqy⟩
          rcases Finset.mem_insert.mp hq with hqk | hq
          · subst q
            rw [← hk] at hqy
            exact hqy.elim (fun h => ⟨i,hi,h⟩) (fun h => ⟨j,hj,h⟩)
          · exact ⟨q,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq),hqy⟩
        · rintro ⟨o,ho,hoy⟩
          obtain ⟨q,hq,hsub⟩ := hm o ho
          exact ⟨q,hq,hsub hoy⟩
      obtain ⟨t,ht,hteq,htsub⟩ := ih u.card hu u rfl
      refine ⟨t,ht,hteq.trans heq, fun o ho => ?_⟩
      obtain ⟨q,hq,hsub⟩ := hm o ho
      obtain ⟨j,hjt,hsub'⟩ := htsub q hq
      exact ⟨j,hjt,hsub.trans hsub'⟩

end InvariantsUniversality.Transport.Intervals


public section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.Intervals

variable {I X : Type*} [LinearOrder X] [MetricSpace X] [OrderClosedTopology X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

omit [LinearOrder X] [MetricSpace X] [OrderClosedTopology X] [CompactSpace X] [Nonempty X] [BorelSpace X] in
private theorem probability_mix (p q : ProbabilityMeasure X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ r : ProbabilityMeasure X, ∀ E : Set X,
      (r : Measure X).real E = a * (p : Measure X).real E + b * (q : Measure X).real E := by
  let σ := ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X)
  have hcoef : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hσ : IsProbabilityMeasure σ := by
    constructor
    simp only [σ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, hcoef]
  refine ⟨⟨σ,hσ⟩, fun E => ?_⟩
  change σ.real E = _
  simp only [σ, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- The exact one-law quota component of the observable interval criterion.
This is not a conditional selection or an independence theorem. -/
theorem compact_interval_quotas_iff_disjoint_sums
    (l r : I → X) (hlr : ∀ i, l i ≤ r i) (b : I → ℝ) :
    (∃ ν : ProbabilityMeasure X, ∀ i, b i ≤ (ν : Measure X).real (Set.Icc (l i) (r i))) ↔
      ∀ s : Finset I, (↑s : Set I).PairwiseDisjoint (fun i => Set.Icc (l i) (r i)) →
        (∑ i ∈ s, b i) ≤ 1 := by
  classical
  let K (i : I) := Set.Icc (l i) (r i)
  have hK (i : I) : IsClosed (K i) := isClosed_Icc
  constructor
  · rintro ⟨ν,hν⟩ s hs
    refine (Finset.sum_le_sum (fun i _ => hν i)).trans ?_
    rw [← measureReal_biUnion_finset hs (fun i _ => (hK i).measurableSet)]
    exact measureReal_le_one
  · intro hd
    let g (i : I) (p : ProbabilityMeasure X) := (p : Measure X).real (K i)
    have hg (i : I) : UpperSemicontinuous (g i) := by
      intro p y hy
      have hypos : 0 < y := lt_of_le_of_lt measureReal_nonneg hy
      have hlower : (p : Measure X) (K i) < ENNReal.ofReal y := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (p : Measure X) (K i))]
        exact (ENNReal.ofReal_lt_ofReal_iff hypos).mpr hy
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (tendsto_id (x := 𝓝 p)) (hK i)
      have hev := eventually_lt_of_limsup_lt (hlim.trans_lt hlower)
      exact hev.mono fun q hq => by
        have hreal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hq
        change (q : Measure X).real (K i) < y
        rw [measureReal_def]
        simpa only [id_eq, ENNReal.toReal_ofReal hypos.le] using hreal
    have : Nonempty (ProbabilityMeasure X) := ⟨⟨Measure.dirac ‹Nonempty X›.some, inferInstance⟩⟩
    apply (compact_quotas_iff_rational_tests g b hg (fun p q a d ha hd had => by
      obtain ⟨m,hm⟩ := probability_mix p q a d ha hd had
      exact ⟨m, fun i => (hm (K i)).ge⟩)).mpr
    intro w hw
    obtain ⟨D,hD,a,ha⟩ := exists_quota_integer_numerators w hw
    have hdsub (s : Finset ↥w.support)
        (hs : (↑s : Set ↥w.support).PairwiseDisjoint (fun j => K j.val)) :
        (∑ j ∈ s, b j.val) ≤ 1 := by
      rw [← Finset.sum_image Subtype.val_injective.injOn]
      apply hd
      rintro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨i',hi',rfl⟩
      rcases Finset.mem_image.mp hj with ⟨j',hj',rfl⟩
      exact hs hi' hj' (fun e => hij (congrArg Subtype.val e))
    obtain ⟨x,hx⟩ := weighted_interval_quota_has_point
      (fun j : ↥w.support => l j.val) (fun j : ↥w.support => r j.val) (fun j => hlr j.val)
      a (fun j => b j.val) (fun h₁ h₂ => add_le_add h₁ h₂) hdsub
    let ν : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
    have hν (j : I) : g j ν = if x ∈ K j then 1 else 0 := by
      change (Measure.dirac x).real (K j) = _
      rw [measureReal_def, Measure.dirac_apply' _ (hK j).measurableSet]
      by_cases h : x ∈ K j <;> simp [h]
    have hwgt (u : I → ℝ) : quotaWeight w u = ∑ j : ↥w.support, (w j : ℝ) * u j := by
      simp only [quotaWeight, Finsupp.sum, Rat.smul_def, Finset.univ_eq_attach]
      exact (Finset.sum_attach w.support (fun j : I => (w j : ℝ) * u j)).symm
    refine ⟨ν,?_⟩
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hD)
    rw [hwgt, hwgt, Finset.mul_sum, Finset.mul_sum]
    simpa only [nsmul_eq_mul, ha, mul_assoc, hν] using hx

end InvariantsUniversality.Transport.Intervals


public section

open Set Topology
namespace InvariantsUniversality.Transport.Intervals

/-- Every compact interval with finite endpoints contained in an open
subset of the extended real line has a slightly larger rational closed
interval still in that open set. The result permits equal endpoints. -/
theorem exists_rational_enlargement {U : Set EReal} (hU : IsOpen U)
    (l r : ℝ) (hlr : l ≤ r)
    (h : Set.Icc (l : EReal) (r : EReal) ⊆ U) :
    ∃ a b : ℚ, a ≤ b ∧
      Set.Icc (l : EReal) (r : EReal) ⊆ Set.Icc ((a : ℝ) : EReal) ((b : ℝ) : EReal) ∧
      Set.Icc ((a : ℝ) : EReal) ((b : ℝ) : EReal) ⊆ U := by
  have hle : (l : EReal) ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hlr
  obtain ⟨d,hdl,hD⟩ := exists_Ioc_subset_of_mem_nhds
    (hU.mem_nhds (h ⟨le_rfl,hle⟩)) ⟨⊥,bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot l)⟩
  obtain ⟨e,hre,hE⟩ := exists_Ico_subset_of_mem_nhds
    (hU.mem_nhds (h ⟨hle,le_rfl⟩)) ⟨⊤,lt_top_iff_ne_top.mpr (EReal.coe_ne_top r)⟩
  obtain ⟨a,hda,hal⟩ := EReal.exists_rat_btwn_of_lt hdl
  obtain ⟨b,hrb,hbe⟩ := EReal.exists_rat_btwn_of_lt hre
  have hab : a ≤ b := Rat.cast_le.mp <| EReal.coe_le_coe_iff.mp
    (hal.le.trans (hle.trans hrb.le))
  refine ⟨a,b,hab,Set.Icc_subset_Icc hal.le hrb.le,?_⟩
  intro x hx
  by_cases hxl : x < (l : EReal)
  · exact hD ⟨hda.trans_le hx.1,hxl.le⟩
  by_cases hrx : (r : EReal) < x
  · exact hE ⟨hrx.le,hx.2.trans_lt hbe⟩
  exact h ⟨le_of_not_gt hxl,le_of_not_gt hrx⟩

end InvariantsUniversality.Transport.Intervals


public section

open Set MeasureTheory
open scoped BigOperators
namespace InvariantsUniversality.Transport.Intervals

abbrev rationalToExtended (q : ℚ) : EReal := ((q : ℝ) : EReal)

private theorem rationalToExtended_mono : Monotone rationalToExtended :=
  fun _ _ h => EReal.coe_le_coe_iff.mpr (Rat.cast_le.mpr h)

variable {S : Type*} [MeasurableSpace S]

/-- The countable rational-interval demands imply the containment test
for every open set of the compact extended line. Input intervals have
finite endpoints; the candidate law is allowed to charge endpoints at
infinity at this stage. -/
theorem interval_containment_open_of_rational
    (l r : S → ℝ) (hlr : ∀ s, l s ≤ r s) (μ : Measure S) (ν : Measure EReal)
    (h : ∀ J : IntervalTag ℚ,
      μ {s | Set.Icc (l s : EReal) (r s : EReal) ⊆ IntervalTag.read rationalToExtended J} ≤
        ν (IntervalTag.read rationalToExtended J))
    (U : Set EReal) (hU : IsOpen U) :
    μ {s | Set.Icc (l s : EReal) (r s : EReal) ⊆ U} ≤ ν U := by
  classical
  let P (J : IntervalTag ℚ) := IntervalTag.read rationalToExtended J
  let A (J : IntervalTag ℚ) := {s | Set.Icc (l s : EReal) (r s : EReal) ⊆ P J}
  let B (s : Finset (IntervalTag ℚ)) : Set S :=
    ⋃ J ∈ s, ⋃ _ : P J ⊆ U, A J
  have hmono : Monotone B := by
    intro s t hst
    apply iUnion₂_mono'
    intro J hJ
    exact ⟨J,hst hJ,Subset.rfl⟩
  have heq : {s | Set.Icc (l s : EReal) (r s : EReal) ⊆ U} = ⋃ f, B f := by
    ext s
    simp only [Set.mem_ofPred_eq, B, Set.mem_iUnion, A, exists_prop]
    constructor
    · intro hsub
      obtain ⟨a,b,hab,hin,hout⟩ := exists_rational_enlargement hU (l s) (r s) (hlr s) hsub
      let J : IntervalTag ℚ := ⟨(a,b),hab⟩
      exact ⟨{J},J,Finset.mem_singleton_self _,hout,hin⟩
    · rintro ⟨f,J,_,hU',hsub⟩
      exact hsub.trans hU'
  have hDir : Directed (· ⊆ ·) B := fun s t =>
    ⟨s ∪ t,hmono Finset.subset_union_left,hmono Finset.subset_union_right⟩
  rw [heq, hDir.measure_iUnion]
  refine iSup_le fun s => ?_
  let s' := s.filter fun J => P J ⊆ U
  obtain ⟨t,ht,heq',hout⟩ := exists_disjoint_merged_cover rationalToExtended rationalToExtended_mono s'
  have htU : (⋃ J ∈ t, P J) ⊆ U := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    have hx' : x ∈ {x | ∃ q ∈ t, x ∈ P q} := hx
    rw [heq'] at hx'
    obtain ⟨q,hq,hxq⟩ := hx'
    exact (Finset.mem_filter.mp hq).2 hxq
  have hBt : B s ⊆ ⋃ J ∈ t, A J := by
    intro x hx
    simp only [B, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨J,hJs,hJU,hxJ⟩ := hx
    obtain ⟨q,hqt,hJq⟩ := hout J (Finset.mem_filter.mpr ⟨hJs,hJU⟩)
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,hxJ.trans hJq⟩⟩
  calc
    μ (B s) ≤ μ (⋃ J ∈ t, A J) := measure_mono hBt
    _ ≤ ∑ J ∈ t, μ (A J) := measure_biUnion_finset_le t A
    _ ≤ ∑ J ∈ t, ν (P J) := Finset.sum_le_sum (fun J _ => h J)
    _ = ν (⋃ J ∈ t, P J) := (measure_biUnion_finset ht
      (fun _ _ => isClosed_Icc.measurableSet)).symm
    _ ≤ ν U := measure_mono htU

end InvariantsUniversality.Transport.Intervals


public section

open Set MeasureTheory
open scoped ENNReal BigOperators
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.Intervals

def neighbors {X Y : Type*} (K : Set (X × Y)) (S : Set X) : Set Y :=
  {y | ∃ x ∈ S, (x,y) ∈ K}

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The literal one-level (support-one) specialization of the published
compact integer-price theorem. Only compact Hall tests are assumed. -/
theorem exists_compact_hall_coupling_of_tests (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (K : Set (X × Y)) (hK : IsClosed K)
    (hHall : ∀ C, IsCompact C → μ C ≤ ν (neighbors K C)) :
    ∃ π : Measure (X × Y), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ π K = 1 := by
  classical
  obtain ⟨π,hπx,hπy,_,hprice,_⟩ :=
    compact_closed_level_primal_and_price_inf μ ν (fun _ : Unit => K) (fun _ => hK)
  have hprobMap : IsProbabilityMeasure (π.map Prod.fst) := hπx ▸ inferInstance
  have hprob : IsProbabilityMeasure π := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  refine ⟨π,hπx,hπy,?_⟩
  apply (ENNReal.toReal_eq_one_iff (π K)).mp
  change π.real K = 1
  refine le_antisymm measureReal_le_one ?_
  by_contra! hlt
  let ε := (1 - π.real K) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨f,g,hf,hg,hfb,hgb,hcover,hcost⟩ := hprice ε hε
  let A : Set X := {x | f x = 0}
  let B : Set Y := {y | g y = 1}
  have hmA : MeasurableSet A := hf (measurableSet_singleton 0)
  have hmB : MeasurableSet B := hg (measurableSet_singleton 1)
  have ha : μ A ≤ ν B := by
    rw [hmA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
    refine iSup_le fun C => iSup_le fun hCA => iSup_le fun hC => (hHall C hC).trans ?_
    apply measure_mono
    rintro y ⟨x,hx,hxy⟩
    have hfx : f x = 0 := hCA hx
    have hh := hcover x y
    simp only [Fintype.sum_unique, hxy, ite_true, hfx, zero_add] at hh
    have hg1 := (hgb y).2
    change g y = 1
    exact le_antisymm (show g y ≤ 1 by simpa using hg1) hh
  have hf01 : (fun x => (f x : ℝ)) = Aᶜ.indicator 1 := by
    funext x
    have hb := hfb x
    have hu : f x ≤ 1 := by simpa using hb.2
    have hl : 0 ≤ f x := hb.1
    by_cases h : f x = 0
    · simp [A,h]
    · have h' : f x = 1 := by omega
      simp [A,h']
  have hg01 : (fun y => (g y : ℝ)) = B.indicator 1 := by
    funext y
    have hb := hgb y
    have hu : g y ≤ 1 := by simpa using hb.2
    have hl : 0 ≤ g y := hb.1
    by_cases h : g y = 1
    · simp [B,h]
    · have h' : g y = 0 := by omega
      simp [B,h']
  rw [hf01,hg01,integral_indicator_one hmA.compl,integral_indicator_one hmB,
    measureReal_compl hmA,probReal_univ,Fintype.sum_unique] at hcost
  have hab : μ.real A ≤ ν.real B := ENNReal.toReal_mono (measure_ne_top ν B) ha
  dsimp [ε] at hcost
  linarith

end InvariantsUniversality.Transport.Intervals


public section

open Set MeasureTheory
open scoped ENNReal
open TopologicalSpace Topology
namespace InvariantsUniversality.Transport.Intervals

abbrev ObservedInterval := IntervalTag ℝ
abbrev ExtendedInterval := IntervalTag EReal

noncomputable def observedToExtended (z : ObservedInterval) : ExtendedInterval :=
  ⟨((z.val.1 : EReal),(z.val.2 : EReal)), EReal.coe_le_coe_iff.mpr z.property⟩

theorem observedToExtended_continuous : Continuous observedToExtended := by
  unfold observedToExtended
  apply Continuous.subtype_mk
  exact (continuous_coe_real_ereal.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_coe_real_ereal.comp (continuous_snd.comp continuous_subtype_val))

noncomputable def extendedToObserved (z : ExtendedInterval) : ObservedInterval :=
  ⟨(min z.val.1.toReal z.val.2.toReal,max z.val.1.toReal z.val.2.toReal),
    (min_le_left _ _).trans (le_max_left _ _)⟩

theorem extendedToObserved_measurable : Measurable extendedToObserved := by
  apply Measurable.subtype_mk
  exact ((measurable_ereal_toReal.comp (measurable_fst.comp measurable_subtype_coe)).min
    (measurable_ereal_toReal.comp (measurable_snd.comp measurable_subtype_coe))).prodMk
    ((measurable_ereal_toReal.comp (measurable_fst.comp measurable_subtype_coe)).max
    (measurable_ereal_toReal.comp (measurable_snd.comp measurable_subtype_coe)))

@[simp] theorem extended_observed_eq (z : ObservedInterval) :
    extendedToObserved (observedToExtended z) = z := by
  apply Subtype.ext
  exact Prod.ext (min_eq_left z.property) (max_eq_right z.property)

/-- Literal incidence used for the compact Hall step. -/
def allowedExtended : Set (EReal × ExtendedInterval) :=
  {p | p.2.val.1 ≤ p.1 ∧ p.1 ≤ p.2.val.2}

theorem isClosed_allowedExtended : IsClosed allowedExtended :=
  (isClosed_le (continuous_fst.comp continuous_subtype_val |>.comp continuous_snd)
      continuous_fst).inter
    (isClosed_le continuous_fst
      (continuous_snd.comp continuous_subtype_val |>.comp continuous_snd))

private theorem isClosed_orderedExtended : IsClosed {z : EReal × EReal | z.1 ≤ z.2} :=
  isClosed_le continuous_fst continuous_snd

instance compactSpace_extendedInterval : CompactSpace ExtendedInterval :=
  isCompact_iff_compactSpace.mp isClosed_orderedExtended.isCompact

/-- The rational containment bounds yield every compact Hall test for
the exact interval membership relation and the actual pushed endpoint law. -/
theorem interval_compact_hall_tests (μ : Measure ObservedInterval) [IsProbabilityMeasure μ]
    (ν : Measure EReal) [IsProbabilityMeasure ν]
    (h : ∀ J : IntervalTag ℚ,
      μ {z | Set.Icc (z.val.1 : EReal) (z.val.2 : EReal) ⊆
        IntervalTag.read rationalToExtended J} ≤ ν (IntervalTag.read rationalToExtended J)) :
    ∀ C : Set EReal, IsCompact C →
      ν C ≤ μ.map observedToExtended (neighbors allowedExtended C) := by
  intro C hC
  let H := neighbors allowedExtended C
  have hHcompact : IsCompact H := by
    have heq : H = Prod.snd '' ((C ×ˢ (univ : Set ExtendedInterval)) ∩ allowedExtended) := by
      ext y
      constructor
      · rintro ⟨x,hx,hK⟩
        exact ⟨(x,y),⟨⟨hx,mem_univ _⟩,hK⟩,rfl⟩
      · rintro ⟨⟨x,y'⟩,⟨⟨hx,_⟩,hK⟩,rfl⟩
        exact ⟨x,hx,hK⟩
    rw [heq]
    exact ((hC.prod isCompact_univ).inter_right isClosed_allowedExtended).image continuous_snd
  have hmC : MeasurableSet C := hC.isClosed.measurableSet
  have hmH : MeasurableSet H := hHcompact.isClosed.measurableSet
  have hevent : {z : ObservedInterval |
      Set.Icc (z.val.1 : EReal) (z.val.2 : EReal) ⊆ Cᶜ} =
      observedToExtended ⁻¹' Hᶜ := by
    ext z
    change (∀ ⦃x⦄, x ∈ Set.Icc (z.val.1 : EReal) (z.val.2 : EReal) → x ∉ C) ↔
      ¬∃ x ∈ C, (x,observedToExtended z) ∈ allowedExtended
    exact ⟨fun h ⟨x,hx,hK⟩ => h hK hx, fun h _ hx hxC => h ⟨_,hxC,hx⟩⟩
  have hOpen := interval_containment_open_of_rational
    (fun z : ObservedInterval => z.val.1) (fun z => z.val.2)
    (fun z => z.property) μ ν h Cᶜ hC.isClosed.isOpen_compl
  have hm := observedToExtended_continuous.measurable
  rw [hevent, ← Measure.map_apply hm hmH.compl] at hOpen
  have hreal := ENNReal.toReal_mono (measure_ne_top ν Cᶜ) hOpen
  change (μ.map observedToExtended).real Hᶜ ≤ ν.real Cᶜ at hreal
  rw [measureReal_compl hmH,measureReal_compl hmC,probReal_univ,probReal_univ] at hreal
  exact (ENNReal.toReal_le_toReal (measure_ne_top ν C)
    (measure_ne_top (μ.map observedToExtended) H)).mp (by
      change ν.real C ≤ (μ.map observedToExtended).real H
      linarith)

end InvariantsUniversality.Transport.Intervals




public section

open Set Topology
namespace InvariantsUniversality.Transport.Intervals

/-- A continuous map from a compact second-countable Borel space to a
Hausdorff Borel space has a Borel section on its actual image. This uses no
arbitrary graph uniformization. The exact measurable image tests are
images of closed subsets of the compact source. -/
theorem exists_borel_section_range {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [mX : MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) :
    ∃ s : Set.range f → X, Measurable s ∧ ∀ y, f (s y) = y.val := by
  classical
  obtain ⟨B,hB⟩ := TopologicalSpace.exists_seq_basis X
  let Q (A : Finset ℕ) : Set X := ⋂ i : ↥A, (B i.val)ᶜ
  have hQ (A : Finset ℕ) : IsClosed (Q A) :=
    isClosed_iInter fun i => (hB.isOpen (Set.mem_range_self i.val)).isClosed_compl
  have hanti {A A' : Finset ℕ} (h : A ⊆ A') : Q A' ⊆ Q A := by
    intro x hx
    exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mp hx ⟨i.val, h i.property⟩
  let G (n : ℕ) (A : Finset ℕ) : Set (Set.range f) :=
    Subtype.val ⁻¹' (f '' Q (insert n A))
  have hG (n : ℕ) (A : Finset ℕ) : MeasurableSet (G n A) :=
    (((hQ (insert n A)).isCompact.image hf).isClosed.measurableSet).preimage
      measurable_subtype_coe
  let p : ℕ → (Set.range f) → Finset ℕ := Nat.rec (fun _ => ∅)
    (fun n pn y => if y ∈ G n (pn y) then insert n (pn y) else pn y)
  have hp0 (y : Set.range f) : p 0 y = ∅ := rfl
  have hps (n : ℕ) (y : Set.range f) :
      p (n+1) y = (if y ∈ G n (p n y) then insert n (p n y) else p n y) := rfl
  let D (n : ℕ) : Set (Set.range f) := {y | y ∈ G n (p n y)}
  have htrace : ∀ n (A : Finset ℕ), MeasurableSet {y | p n y = A} := by
    intro n
    induction n with
    | zero =>
      intro A
      by_cases hA : (∅ : Finset ℕ) = A <;> simp [hp0, hA]
    | succ n ih =>
      have hn : D n = ⋃ A : Finset ℕ, ({y | p n y = A} ∩ G n A) := by
        ext y
        simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨p n y,rfl,h⟩, by rintro ⟨A,rfl,h⟩; exact h⟩
      have hDn : MeasurableSet (D n) := hn ▸
        MeasurableSet.iUnion (fun A => (ih A).inter (hG n A))
      intro F
      have heq : {y | p (n+1) y = F} =
          (D n ∩ ⋃ A : Finset ℕ, if insert n A = F then {y | p n y = A} else ∅) ∪
          (D n)ᶜ ∩ {y | p n y = F} := by
        ext y
        by_cases hy : y ∈ D n
        · have h : y ∈ G n (p n y) := hy
          simp only [hps, ite_eq_left h, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_iUnion, hy, true_and, not_true_eq_false,
            false_and, or_false]
          constructor
          · intro h
            exact ⟨p n y, by simp [h]⟩
          · rintro ⟨A,hA⟩
            split at hA
            · have hxy : p n y = A := hA
              rwa [hxy]
            · exact False.elim hA
        · have h : y ∉ G n (p n y) := hy
          simp [hps, h, hy]
      rw [heq]
      exact (hDn.inter (MeasurableSet.iUnion fun A => by
        split <;> first | exact ih A | exact MeasurableSet.empty)).union
          (hDn.compl.inter (ih F))
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have hn : D n = ⋃ A : Finset ℕ, ({y | p n y = A} ∩ G n A) := by
      ext y
      simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨p n y,rfl,h⟩, by rintro ⟨A,rfl,h⟩; exact h⟩
    rw [hn]
    exact MeasurableSet.iUnion fun A => (htrace n A).inter (hG n A)
  let K (y : Set.range f) (n : ℕ) : Set X := (f ⁻¹' {y.val}) ∩ Q (p n y)
  have hKclosed (y : Set.range f) (n : ℕ) : IsClosed (K y n) :=
    (isClosed_singleton.preimage hf).inter (hQ (p n y))
  have hKsub (y : Set.range f) (n : ℕ) : K y (n+1) ⊆ K y n := by
    have h : p n y ⊆ p (n+1) y := by
      rw [hps]
      split
      · exact Finset.subset_insert _ _
      · exact Subset.rfl
    exact inter_subset_inter_right _ (hanti h)
  have hKne (y : Set.range f) (n : ℕ) : (K y n).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := y.property
      refine ⟨x,⟨hx,?_⟩⟩
      simp [Q,hp0]
    | succ n ih =>
      by_cases h : y ∈ G n (p n y)
      · obtain ⟨x,hx,hfx⟩ := show y.val ∈ f '' Q (insert n (p n y)) from h
        exact ⟨x,⟨hfx, by simpa only [hps,ite_eq_left h] using hx⟩⟩
      · simpa only [K,hps,ite_eq_right h] using ih
  have hAll (y : Set.range f) : (⋂ n, K y n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (K y)
      (hKsub y) (hKne y) (hKclosed y 0).isCompact (hKclosed y)
  choose s hs using hAll
  have hstep (y : Set.range f) (n : ℕ) : s y ∈ K y n := Set.mem_iInter.mp (hs y) n
  have htest (n : ℕ) : s ⁻¹' B n = (D n)ᶜ := by
    ext y
    change s y ∈ B n ↔ y ∉ G n (p n y)
    constructor
    · intro h hn
      have hsn : s y ∈ Q (insert n (p n y)) := by
        simpa only [hps, ite_eq_left hn] using (hstep y (n+1)).2
      exact (Set.mem_iInter.mp hsn ⟨n,Finset.mem_insert_self _ _⟩) h
    · intro h
      by_contra hn
      have hsn : s y ∈ Q (insert n (p n y)) := by
        apply Set.mem_iInter.mpr
        intro j
        rcases Finset.mem_insert.mp j.property with hje | hje
        · change s y ∉ B j.val
          rwa [hje]
        · exact Set.mem_iInter.mp (hstep y n).2 ⟨j.val,hje⟩
      exact h ⟨s y,hsn,(hstep y n).1⟩
  refine ⟨s, ?_, fun y => (hstep y 0).1⟩
  have heq : mX = MeasurableSpace.generateFrom (Set.range B) :=
    BorelSpace.measurable_eq.trans hB.borel_eq_generateFrom
  rw [heq]
  apply measurable_generateFrom
  rintro _ ⟨n,rfl⟩
  rw [htest]
  exact (hD n).compl

end InvariantsUniversality.Transport.Intervals


public section

open Set MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal NNReal

namespace InvariantsUniversality.Transport.Intervals

variable {Ω Z : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- The evaluation structure on probability laws is measurable from
their actual narrow Borel structure. -/
theorem measurable_probability_coe [HasOuterApproxClosed Ω] :
    @Measurable (ProbabilityMeasure Ω) (Measure Ω) (borel (ProbabilityMeasure Ω))
      inferInstance (fun p => (p : Measure Ω)) := by
  let _ : MeasurableSpace (ProbabilityMeasure Ω) := borel _
  have : BorelSpace (ProbabilityMeasure Ω) := ⟨rfl⟩
  let u : ProbabilityMeasure Ω → Measure Ω := fun p => p.val
  have (p : ProbabilityMeasure Ω) : IsProbabilityMeasure (u p) := p.property
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro C hC
  have hU : UpperSemicontinuous (fun p : ProbabilityMeasure Ω => (u p) C) := by
    intro p a ha
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_id (x := 𝓝 p)) hC
    exact eventually_lt_of_limsup_lt (h.trans_lt ha)
  exact hU.measurable

variable [MeasurableSpace Z]

/-- A Markov kernel is measurable into the actual narrow probability
space. It suffices to check finite-coordinate open cylinders of bounded
continuous test integrals since the narrow topology is second countable. -/
theorem measurable_probability_of_kernel
    [SecondCountableTopology (ProbabilityMeasure Ω)]
    (κ : Kernel Z Ω) [IsMarkovKernel κ] :
    @Measurable Z (ProbabilityMeasure Ω) inferInstance (borel (ProbabilityMeasure Ω))
      (fun z => ⟨κ z, inferInstance⟩) := by
  let p : Z → ProbabilityMeasure Ω := fun z => ⟨κ z,inferInstance⟩
  let W : ProbabilityMeasure Ω → (BoundedContinuousFunction Ω ℝ≥0) → ℝ≥0 := fun v f => v.toWeakDualBCNN f
  have heq : inferInstanceAs (TopologicalSpace (ProbabilityMeasure Ω)) =
      TopologicalSpace.induced W (Pi.topologicalSpace :
        TopologicalSpace ((BoundedContinuousFunction Ω ℝ≥0) → ℝ≥0)) := by
    let L : WeakDual ℝ≥0 (BoundedContinuousFunction Ω ℝ≥0) →
        BoundedContinuousFunction Ω ℝ≥0 → ℝ≥0 := fun v f => v f
    have h₁ : inferInstanceAs (TopologicalSpace (ProbabilityMeasure Ω)) =
        TopologicalSpace.induced (ProbabilityMeasure.toWeakDualBCNN (Ω := Ω)) inferInstance := by
      change TopologicalSpace.induced (ProbabilityMeasure.toFiniteMeasure (Ω := Ω))
        (TopologicalSpace.induced (FiniteMeasure.toWeakDualBCNN (Ω := Ω)) inferInstance) = _
      exact induced_compose
    have h₂ : inferInstanceAs (TopologicalSpace (WeakDual ℝ≥0
        (BoundedContinuousFunction Ω ℝ≥0))) = TopologicalSpace.induced L Pi.topologicalSpace := rfl
    exact h₁.trans ((congrArg (TopologicalSpace.induced
      (ProbabilityMeasure.toWeakDualBCNN (Ω := Ω))) h₂).trans induced_compose)
  have hgen := heq.trans (by rw [pi_eq_generateFrom, induced_generateFrom_eq])
  rw [borel_eq_generateFrom_of_subbasis hgen]
  apply measurable_generateFrom
  rintro _ ⟨E,⟨U,I,hU,rfl⟩,rfl⟩
  have hevent : p ⁻¹' (W ⁻¹' (Set.pi (↑I) U)) =
      ⋂ f : ↥I, {z | W (p z) f.val ∈ U f.val} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_iInter, Set.mem_ofPred_eq,
      Finset.mem_coe, Subtype.forall]
  change MeasurableSet (p ⁻¹' (W ⁻¹' (Set.pi (↑I) U)))
  rw [hevent]
  exact MeasurableSet.iInter fun f => by
    have hf : Measurable fun z => W (p z) f.val := by
      change Measurable fun z => (∫⁻ y, (f.val y : ℝ≥0∞) ∂κ z).toNNReal
      exact f.val.continuous.measurable.coe_nnreal_ennreal.lintegral_kernel.ennreal_toNNReal
    exact hf (hU f.val f.property).measurableSet

end InvariantsUniversality.Transport.Intervals


public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal
namespace InvariantsUniversality.Transport.Intervals

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [MeasurableSpace Z]

/-- A field of compatible compactly supported couplings can be selected
as one actual Markov kernel, with both marginal laws exact almost
everywhere. No measurability of individual choices is an assumption. -/
theorem exists_markov_kernel_of_compact_couplings (ρ : Measure Z)
    (μ : ProbabilityMeasure X) (κ : Kernel Z Y) [IsMarkovKernel κ]
    (K : Set (X × Y)) (hK : IsClosed K)
    (hfit : ∀ᵐ z ∂ρ, ∃ p : ProbabilityMeasure (X × Y), p.map Prod.fst = μ ∧
      p.map Prod.snd = (⟨κ z,inferInstance⟩ : ProbabilityMeasure Y) ∧
      (p : Measure (X × Y)) K = 1) :
    ∃ η : Kernel Z (X × Y), IsMarkovKernel η ∧
      ∀ᵐ z ∂ρ, (η z).map Prod.fst = (μ : Measure X) ∧
        (η z).map Prod.snd = κ z ∧ η z K = 1 := by
  classical
  have hpY : SeparableSpace (ProbabilityMeasure Y) :=
    isSeparable_univ_iff.mp ((isCompact_univ (X := ProbabilityMeasure Y)).isSeparable)
  have hpXY : SeparableSpace (ProbabilityMeasure (X × Y)) :=
    isSeparable_univ_iff.mp ((isCompact_univ (X := ProbabilityMeasure (X × Y))).isSeparable)
  let _ : MeasurableSpace (ProbabilityMeasure Y) := borel _
  let _ : MeasurableSpace (ProbabilityMeasure (X × Y)) := borel _
  have : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  have : BorelSpace (ProbabilityMeasure (X × Y)) := ⟨rfl⟩
  let Q := {p : ProbabilityMeasure (X × Y) | p.map Prod.fst = μ ∧
    (p : Measure (X × Y)) K = 1}
  have hQ : IsClosed Q := by
    have hU : UpperSemicontinuous (fun p : ProbabilityMeasure (X × Y) => (p : Measure (X × Y)) K) := by
      intro p a ha
      exact eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (tendsto_id (x := 𝓝 p)) hK).trans_lt ha)
    have hC : IsClosed {p : ProbabilityMeasure (X × Y) | 1 ≤ (p : Measure (X × Y)) K} :=
      hU.isClosed_preimage 1
    simp only [one_le_prob_iff] at hC
    exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter hC
  have : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hQ.isCompact
  let f : ↥Q → ProbabilityMeasure Y := fun p => p.val.map Prod.snd
  have hf : Continuous f :=
    (ProbabilityMeasure.continuous_map continuous_snd).comp continuous_subtype_val
  obtain ⟨s,hs,hfs⟩ := exists_borel_section_range f hf
  let d : ProbabilityMeasure (X × Y) :=
    ⟨Measure.dirac (‹Nonempty X›.some,‹Nonempty Y›.some),inferInstance⟩
  let t (q : ProbabilityMeasure Y) : ProbabilityMeasure (X × Y) :=
    if h : q ∈ Set.range f then (s ⟨q,h⟩).val else d
  have ht : Measurable t := by
    apply measurable_of_restrict_of_restrict_compl (isCompact_range hf).isClosed.measurableSet
    · have heq : (Set.range f).domRestrict t = fun q => (s q).val := by
        funext q
        change (if h : q.val ∈ Set.range f then (s ⟨q.val,h⟩).val else d) = (s q).val
        rw [dite_eq_left q.property]
      rw [heq]
      exact measurable_subtype_coe.comp hs
    · have heq : (Set.range f)ᶜ.domRestrict t = fun _ => d := by
        funext q
        change (if h : q.val ∈ Set.range f then (s ⟨q.val,h⟩).val else d) = d
        rw [dite_eq_right q.property]
      rw [heq]
      exact measurable_const
  let q (z : Z) : ProbabilityMeasure Y := ⟨κ z,inferInstance⟩
  have hq : Measurable q := measurable_probability_of_kernel κ
  let η : Kernel Z (X × Y) := ⟨fun z => (t (q z) : Measure (X × Y)),
    measurable_probability_coe.comp (ht.comp hq)⟩
  have hη : IsMarkovKernel η := ⟨fun z => (t (q z)).property⟩
  refine ⟨η,hη,?_⟩
  filter_upwards [hfit] with z hz
  obtain ⟨p,hp₁,hp₂,hpK⟩ := hz
  have hqr : q z ∈ Set.range f := ⟨⟨p,hp₁,hpK⟩,hp₂⟩
  let p' := s ⟨q z,hqr⟩
  have he : t (q z) = p'.val := by
    change (if h : q z ∈ Set.range f then (s ⟨q z,h⟩).val else d) = _
    rw [dite_eq_left hqr]
  have hηz : η z = (p'.val : Measure (X × Y)) := by
    change ((t (q z) : ProbabilityMeasure (X × Y)) : Measure (X × Y)) = _
    rw [he]
  rw [hηz]
  refine ⟨?_,?_,p'.property.2⟩
  · exact congrArg Subtype.val p'.property.1
  · exact congrArg Subtype.val (hfs ⟨q z,hqr⟩)

end InvariantsUniversality.Transport.Intervals


public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Intervals

noncomputable local instance : MetricSpace EReal := metrizableSpaceMetric EReal

private instance : Nonempty ExtendedInterval := ⟨⟨(0,0), le_rfl⟩⟩

/-- The book’s actual rational interval containment event. -/
def containsRational (J : IntervalTag ℚ) : Set ObservedInterval :=
  {z | Set.Icc (z.val.1 : EReal) (z.val.2 : EReal) ⊆
      IntervalTag.read rationalToExtended J}

theorem measurableSet_containsRational (J : IntervalTag ℚ) : MeasurableSet (containsRational J) := by
  have heq : containsRational J = {z : ObservedInterval |
      (J.val.1 : ℝ) ≤ z.val.1 ∧ z.val.2 ≤ (J.val.2 : ℝ)} := by
    ext z
    exact (Set.Icc_subset_Icc_iff (EReal.coe_le_coe_iff.mpr z.property)).trans
      (and_congr EReal.coe_le_coe_iff EReal.coe_le_coe_iff)
  rw [heq]
  exact (measurableSet_le measurable_const (measurable_fst.comp measurable_subtype_coe)).inter
    (measurableSet_le (measurable_snd.comp measurable_subtype_coe) measurable_const)

variable {Z : Type*} [MeasurableSpace Z]

noncomputable def intervalDemand (ρ : Measure Z) (κ : Kernel Z ObservedInterval)
    (J : IntervalTag ℚ) : ℝ :=
  (essSup (fun z => κ z (containsRational J)) ρ).toReal

def allowedObserved : Set (ObservedInterval × ℝ) :=
  {p | p.1.val.1 ≤ p.2 ∧ p.2 ≤ p.1.val.2}

theorem measurableSet_allowedObserved : MeasurableSet allowedObserved :=
  (measurableSet_le (measurable_fst.comp measurable_subtype_coe |>.comp measurable_fst)
      measurable_snd).inter
    (measurableSet_le measurable_snd
      (measurable_snd.comp measurable_subtype_coe |>.comp measurable_fst))

/-- Sufficiency, with an actual Borel conditional law of interval and
selection jointly. The interval marginal is the original kernel, the
selection marginal is one fixed real law, and interval membership has
conditional probability one. -/
theorem exists_interval_selection_kernel_of_disjoint_demands
    (ρ : Measure Z) (κ : Kernel Z ObservedInterval) [IsMarkovKernel κ]
    (hpack : ∀ s : Finset (IntervalTag ℚ),
      (↑s : Set (IntervalTag ℚ)).PairwiseDisjoint (IntervalTag.read rationalToExtended) →
        (∑ J ∈ s, intervalDemand ρ κ J) ≤ 1) :
    ∃ (ν : ProbabilityMeasure ℝ) (η : Kernel Z (ObservedInterval × ℝ)),
      IsMarkovKernel η ∧ ∀ᵐ z ∂ρ,
        (η z).map Prod.fst = κ z ∧ (η z).map Prod.snd = (ν : Measure ℝ) ∧
        η z allowedObserved = 1 := by
  classical
  obtain ⟨ν,hν⟩ := (compact_interval_quotas_iff_disjoint_sums
    (fun J : IntervalTag ℚ => rationalToExtended J.val.1)
    (fun J : IntervalTag ℚ => rationalToExtended J.val.2)
    (fun J => EReal.coe_le_coe_iff.mpr (Rat.cast_le.mpr J.property))
    (intervalDemand ρ κ)).mpr hpack
  have hd (J : IntervalTag ℚ) : essSup (fun z => κ z (containsRational J)) ρ ≤ 1 :=
    essSup_le_of_ae_le 1 (ae_of_all _ fun _ => prob_le_one)
  have hJ : ∀ᵐ z ∂ρ, ∀ J,
      κ z (containsRational J) ≤ (ν : Measure EReal) (IntervalTag.read rationalToExtended J) :=
    ae_all_iff.mpr fun J => (ENNReal.ae_le_essSup _).mono fun z hz =>
      hz.trans ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hd J))
        (measure_ne_top (ν : Measure EReal) _)).mp (hν J))
  let κ' := κ.map observedToExtended
  have hme := observedToExtended_continuous.measurable
  have : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map κ hme
  have hfit : ∀ᵐ z ∂ρ, ∃ p : ProbabilityMeasure (EReal × ExtendedInterval),
      p.map Prod.fst = ν ∧ p.map Prod.snd = (⟨κ' z,inferInstance⟩ : ProbabilityMeasure ExtendedInterval) ∧
      (p : Measure (EReal × ExtendedInterval)) allowedExtended = 1 := by
    filter_upwards [hJ] with z hz
    have hzHall := interval_compact_hall_tests (κ z) (ν : Measure EReal) hz
    have hk : κ' z = (κ z).map observedToExtended := Kernel.map_apply κ hme z
    obtain ⟨p,hp₁,hp₂,hpk⟩ := exists_compact_hall_coupling_of_tests
      (ν : Measure EReal) (κ' z) allowedExtended isClosed_allowedExtended
      (fun C hC => hk.symm ▸ hzHall C hC)
    have : IsProbabilityMeasure (p.map Prod.fst) := hp₁ ▸ inferInstance
    have hp : IsProbabilityMeasure p := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    exact ⟨⟨p,hp⟩,Subtype.ext hp₁,Subtype.ext hp₂,hpk⟩
  obtain ⟨η,hη,hηdata⟩ := exists_markov_kernel_of_compact_couplings ρ ν κ'
    allowedExtended isClosed_allowedExtended hfit
  have : IsMarkovKernel η := hη
  let ψ (p : EReal × ExtendedInterval) : ObservedInterval × ℝ :=
    (extendedToObserved p.2,p.1.toReal)
  have hψ : Measurable ψ :=
    (extendedToObserved_measurable.comp measurable_snd).prodMk
      (measurable_ereal_toReal.comp measurable_fst)
  let ηReal := η.map ψ
  let νReal := ν.map EReal.toReal
  refine ⟨νReal,ηReal,Kernel.IsMarkovKernel.map η hψ,?_⟩
  filter_upwards [hηdata] with z hz
  obtain ⟨hx,hy,hK⟩ := hz
  have ht : (ηReal z) = (η z).map ψ := Kernel.map_apply η hψ z
  have hF : Prod.fst ∘ ψ = extendedToObserved ∘ Prod.snd := rfl
  have hS : Prod.snd ∘ ψ = EReal.toReal ∘ Prod.fst := rfl
  have hret : extendedToObserved ∘ observedToExtended = id :=
    funext extended_observed_eq
  refine ⟨?_,?_,?_⟩
  · rw [ht, Measure.map_map measurable_fst hψ, hF,
      ← Measure.map_map extendedToObserved_measurable measurable_snd,hy,
      Kernel.map_apply κ hme, Measure.map_map extendedToObserved_measurable hme,hret,Measure.map_id]
  · rw [ht, Measure.map_map measurable_snd hψ,hS,
      ← Measure.map_map measurable_ereal_toReal measurable_fst,hx]
    rfl
  · let R : Set ExtendedInterval := {w | observedToExtended (extendedToObserved w) = w}
    have hmR : MeasurableSet R :=
      measurableSet_eq_fun (hme.comp extendedToObserved_measurable) measurable_id
    have hRpre : observedToExtended ⁻¹' R = Set.univ := by
      ext w
      simp [R, extended_observed_eq]
    have hR1 : η z (Prod.snd ⁻¹' R) = 1 := by
      rw [← Measure.map_apply measurable_snd hmR,hy,Kernel.map_apply κ hme,
        Measure.map_apply hme hmR,hRpre,measure_univ]
    have hAeR : ∀ᵐ p ∂η z, p.2 ∈ R :=
      (ae_iff_prob_eq_one (measurable_mem.mpr (hmR.preimage measurable_snd))).mpr hR1
    have hAeK : ∀ᵐ p ∂η z, p ∈ allowedExtended :=
      (ae_iff_prob_eq_one (measurable_mem.mpr isClosed_allowedExtended.measurableSet)).mpr hK
    rw [ht, Measure.map_apply hψ measurableSet_allowedObserved]
    apply (ae_iff_prob_eq_one (measurable_mem.mpr (measurableSet_allowedObserved.preimage hψ))).mp
    filter_upwards [hAeK,hAeR] with p hpK hpR
    let w := extendedToObserved p.2
    have hw : observedToExtended w = p.2 := hpR
    change p.2.val.1 ≤ p.1 ∧ p.1 ≤ p.2.val.2 at hpK
    rw [← hw] at hpK
    have hpLo : (w.val.1 : EReal) ≤ p.1 := hpK.1
    have hpHi : p.1 ≤ (w.val.2 : EReal) := hpK.2
    have hb : p.1 ≠ ⊥ := (EReal.bot_lt_coe _ |>.trans_le hpLo).ne'
    have ht' : p.1 ≠ ⊤ := (hpHi.trans_lt (EReal.coe_lt_top _)).ne
    exact ⟨EReal.toReal_le_toReal hpLo (EReal.coe_ne_bot _) ht',
      EReal.toReal_le_toReal hpHi hb (EReal.coe_ne_top _)⟩


/-- Necessity of every finite disjoint test from any physical Markov
extension with one fixed real marginal for the selection. -/
theorem disjoint_demands_of_interval_selection_kernel
    (ρ : Measure Z) (κ : Kernel Z ObservedInterval) [IsMarkovKernel κ]
    (ν : ProbabilityMeasure ℝ) (η : Kernel Z (ObservedInterval × ℝ)) [IsMarkovKernel η]
    (hη : ∀ᵐ z ∂ρ, (η z).map Prod.fst = κ z ∧
      (η z).map Prod.snd = (ν : Measure ℝ) ∧ η z allowedObserved = 1) :
    ∀ s : Finset (IntervalTag ℚ),
      (↑s : Set (IntervalTag ℚ)).PairwiseDisjoint (IntervalTag.read rationalToExtended) →
        (∑ J ∈ s, intervalDemand ρ κ J) ≤ 1 := by
  let ν' := ν.map ((↑) : ℝ → EReal)
  have hJ (J : IntervalTag ℚ) :
      intervalDemand ρ κ J ≤ (ν' : Measure EReal).real (IntervalTag.read rationalToExtended J) := by
    apply ENNReal.toReal_mono (measure_ne_top (ν' : Measure EReal) _)
    apply essSup_le_of_ae_le _ _ Filter.isCobounded_le_of_bot
    filter_upwards [hη] with z hz
    obtain ⟨hfst,hsnd,hK⟩ := hz
    have hPJ : MeasurableSet (IntervalTag.read rationalToExtended J) :=
      isClosed_Icc.measurableSet
    rw [← hfst, Measure.map_apply measurable_fst (measurableSet_containsRational J),
      ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_coe_real_ereal.measurable hPJ, ← hsnd,
      Measure.map_apply measurable_snd (hPJ.preimage
        continuous_coe_real_ereal.measurable)]
    apply measure_mono_ae
    have hAe : ∀ᵐ p ∂η z, p ∈ allowedObserved :=
      (ae_iff_prob_eq_one (measurable_mem.mpr measurableSet_allowedObserved)).mpr hK
    filter_upwards [hAe] with p hp hp'
    exact hp' ⟨EReal.coe_le_coe_iff.mpr hp.1,EReal.coe_le_coe_iff.mpr hp.2⟩
  intro s hs
  refine (Finset.sum_le_sum (fun J _ => hJ J)).trans ?_
  rw [← measureReal_biUnion_finset hs (fun _ _ => isClosed_Icc.measurableSet)]
  exact measureReal_le_one

end InvariantsUniversality.Transport.Intervals


public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Intervals

instance observedInterval_polish : PolishSpace ObservedInterval :=
  (isClosed_le (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    continuous_snd).polishSpace

instance observedInterval_nonempty : Nonempty ObservedInterval :=
  ⟨⟨(0,0),le_rfl⟩⟩

variable {Z : Type*} [MeasurableSpace Z]

/-- Observable interval criterion (the book's closed rational test
intervals, including singletons). The extension is an actual joint
probability law. It has exactly the prescribed observation marginal,
its selection is a real independent of the observed parameter, and the
selection belongs to the observed interval almost surely. The bound
intervalDemand is defined by the actual conditional kernel of the
observed law and its essential supremum. -/
theorem observable_interval_criterion
    (obs : ProbabilityMeasure (Z × ObservedInterval)) :
    (∃ (ν : ProbabilityMeasure ℝ) (τ : ProbabilityMeasure (Z × (ObservedInterval × ℝ))),
      (τ : Measure (Z × (ObservedInterval × ℝ))).map (Prod.map id Prod.fst) = (obs : Measure (Z × ObservedInterval)) ∧
      (τ : Measure (Z × (ObservedInterval × ℝ))).map (Prod.map id Prod.snd) =
        (obs : Measure (Z × ObservedInterval)).fst.prod (ν : Measure ℝ) ∧
      (τ : Measure (Z × (ObservedInterval × ℝ))) (Prod.snd ⁻¹' allowedObserved) = 1) ↔
    ∀ s : Finset (IntervalTag ℚ),
      (↑s : Set (IntervalTag ℚ)).PairwiseDisjoint (IntervalTag.read rationalToExtended) →
      (∑ J ∈ s, intervalDemand (obs : Measure (Z × ObservedInterval)).fst
        (obs : Measure (Z × ObservedInterval)).condKernel J) ≤ 1 := by
  let P : Measure (Z × ObservedInterval) := obs
  let m := P.fst
  let κ := P.condKernel
  have hsource : m ⊗ₘ κ = P := Measure.disintegrate P κ
  have hmass : MeasurableSet (Prod.snd ⁻¹' allowedObserved : Set (Z × (ObservedInterval × ℝ))) :=
    measurableSet_allowedObserved.preimage measurable_snd
  constructor
  · rintro ⟨ν,τ,hP,hM,hK⟩
    let T : Measure (Z × (ObservedInterval × ℝ)) := τ
    let η := T.condKernel
    change T.map (Prod.map id Prod.fst) = P at hP
    change T.map (Prod.map id Prod.snd) = m.prod (ν : Measure ℝ) at hM
    have htf : T.fst = m := by
      unfold m Measure.fst
      rw [← hP,Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
      rfl
    have hecomp : m ⊗ₘ η = T := by
      rw [← htf]
      exact Measure.disintegrate T η
    have hP' : P = P.fst ⊗ₘ (η.map Prod.fst) := calc
      P = T.map (Prod.map id Prod.fst) := hP.symm
      _ = (m ⊗ₘ η).map (Prod.map id Prod.fst) := congrArg _ hecomp.symm
      _ = P.fst ⊗ₘ η.map Prod.fst := (Measure.compProd_map measurable_fst).symm
    have hκ : (η.map Prod.fst) =ᵐ[m] κ := eq_condKernel_of_measure_eq_compProd _ hP'
    let kν := Kernel.const Z (ν : Measure ℝ)
    have hM' : m ⊗ₘ (η.map Prod.snd) = m ⊗ₘ kν := by
      rw [Measure.compProd_map measurable_snd,hecomp,hM,Measure.compProd_const]
    have : IsMarkovKernel (η.map Prod.snd) := Kernel.IsMarkovKernel.map η measurable_snd
    have hν : (η.map Prod.snd) =ᵐ[m] kν := by
      let R := m ⊗ₘ kν
      have hRfst : R.fst = m := Measure.fst_compProd m kν
      have hR : R = R.fst ⊗ₘ η.map Prod.snd := by rw [hRfst]; exact hM'.symm
      have hleft : (η.map Prod.snd) =ᵐ[m] R.condKernel := by
        have he : (η.map Prod.snd) =ᵐ[R.fst] R.condKernel :=
          eq_condKernel_of_measure_eq_compProd (η.map Prod.snd) hR
        simpa only [hRfst] using he
      have hright : R.condKernel =ᵐ[m] kν := condKernel_compProd m kν
      exact Filter.EventuallyEq.trans hleft hright
    have h0 : T (Prod.snd ⁻¹' allowedObserved)ᶜ = 0 :=
      (prob_compl_eq_zero_iff hmass).mpr hK
    rw [← hecomp, Measure.compProd_apply hmass.compl] at h0
    have h01 : ∫⁻ z, η z allowedObservedᶜ ∂m = 0 := by
      exact h0
    have hAe := (lintegral_eq_zero_iff (Kernel.measurable_coe η measurableSet_allowedObserved.compl)).mp h01
    refine disjoint_demands_of_interval_selection_kernel m κ ν η ?_
    filter_upwards [hκ,hν,hAe] with z hz₁ hz₂ hza
    refine ⟨?_,?_,(prob_compl_eq_zero_iff measurableSet_allowedObserved).mp hza⟩
    · rwa [Kernel.map_apply η measurable_fst] at hz₁
    · rwa [Kernel.map_apply η measurable_snd, Kernel.const_apply] at hz₂
  · intro hd
    obtain ⟨ν,η,hη,hdata⟩ := exists_interval_selection_kernel_of_disjoint_demands m κ hd
    have : IsMarkovKernel η := hη
    let τ : ProbabilityMeasure (Z × (ObservedInterval × ℝ)) := ⟨m ⊗ₘ η,inferInstance⟩
    refine ⟨ν,τ,?_⟩
    change (m ⊗ₘ η).map (Prod.map id Prod.fst) = P ∧
      (m ⊗ₘ η).map (Prod.map id Prod.snd) = m.prod (ν : Measure ℝ) ∧
      (m ⊗ₘ η) (Prod.snd ⁻¹' allowedObserved) = 1
    have : IsMarkovKernel (η.map Prod.fst) := Kernel.IsMarkovKernel.map η measurable_fst
    have : IsMarkovKernel (η.map Prod.snd) := Kernel.IsMarkovKernel.map η measurable_snd
    refine ⟨?_,?_,?_⟩
    · rw [← Measure.compProd_map measurable_fst,← hsource]
      apply Measure.compProd_congr
      exact hdata.mono fun z h => (Kernel.map_apply η measurable_fst z).trans h.1
    · rw [← Measure.compProd_map measurable_snd,← Measure.compProd_const]
      apply Measure.compProd_congr
      exact hdata.mono fun z h => (Kernel.map_apply η measurable_snd z).trans h.2.1
    · rw [Measure.compProd_apply hmass]
      change (∫⁻ z, η z allowedObserved ∂m) = 1
      calc
        _ = ∫⁻ _z, (1 : ℝ≥0∞) ∂m := lintegral_congr_ae (hdata.mono fun _ h => h.2.2)
        _ = 1 := by simp


/-- Raw observed endpoints that are ordered almost surely are represented
faithfully by the ordered-endpoint model in the theorem. The transport is
the identity on the raw observed coordinates almost surely, including
the parameter. -/
theorem observed_ordered_subtype_faithful
    (P : ProbabilityMeasure (Z × (ℝ × ℝ)))
    (hordered : (P : Measure (Z × (ℝ × ℝ))) {z | z.2.1 ≤ z.2.2} = 1) :
    ∃ Q : ProbabilityMeasure (Z × ObservedInterval),
      (Q : Measure (Z × ObservedInterval)).map (Prod.map id Subtype.val) =
        (P : Measure (Z × (ℝ × ℝ))) := by
  let order (x : ℝ × ℝ) : ObservedInterval :=
    ⟨(min x.1 x.2,max x.1 x.2), (min_le_left _ _).trans (le_max_left _ _)⟩
  have hm : Measurable order := by
    apply Measurable.subtype_mk
    exact (measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd)
  have hme : Measurable (Prod.map (id : Z → Z) order) := measurable_id.prodMap hm
  let Q := P.map (Prod.map (id : Z → Z) order)
  refine ⟨Q,?_⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
    (measurable_id.prodMap measurable_subtype_coe) hme]
  have ha : ∀ᵐ z ∂(P : Measure (Z × (ℝ × ℝ))), z.2.1 ≤ z.2.2 :=
    (ae_iff_prob_eq_one (measurable_mem.mpr (measurableSet_le
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)))).mpr hordered
  trans (P : Measure (Z × (ℝ × ℝ))).map id
  · apply Measure.map_congr
    exact ha.mono fun z hz => by
      change (z.1,min z.2.1 z.2.2,max z.2.1 z.2.2) = z
      rw [min_eq_left hz,max_eq_right hz]
  · exact Measure.map_id

end InvariantsUniversality.Transport.Intervals
