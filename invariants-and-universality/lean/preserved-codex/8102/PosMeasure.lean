import PosPart
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Polish

open Set MeasureTheory ProbabilityTheory Filter

namespace FD

section Product

variable {X : ℕ → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {A B C : Set ℕ}

theorem law_dom (A : Set ℕ) :
    (Measure.infinitePi μ).map A.domRestrict = law μ A :=
  Measure.infinitePi_map_restrict' μ

theorem law_all :
    (Measure.infinitePi μ).map (fun x (i : (univ : Set ℕ)) => x i.val) = law μ univ :=
  law_dom μ univ

theorem law_single (i : ℕ) :
    (law μ {i}).map (fun x => x ⟨i, mem_singleton i⟩) = μ i :=
  Measure.infinitePi_map_eval (fun j : ({i} : Set ℕ) => μ j.val) ⟨i, mem_singleton i⟩

theorem law_rest (h : B ⊆ A) : (law μ A).map (rest h) = law μ B := by
  rw [← law_dom μ A, Measure.map_map (by unfold rest; fun_prop) (by fun_prop)]
  exact law_dom μ B

/-- Independence is taken under the actual countable product even when both blocks are infinite. -/
theorem law_split (h : A = B ∪ C) (d : Disjoint B C) :
    (law μ A).map (fun x =>
      (rest (show B ⊆ A by rw [h]; exact subset_union_left) x,
       rest (show C ⊆ A by rw [h]; exact subset_union_right) x)) =
    (law μ B).prod (law μ C) := by
  have hi : IndepFun (B.domRestrict (π := X)) (C.domRestrict (π := X)) (Measure.infinitePi μ) :=
    (iIndepFun_infinitePi (P := μ) (X := fun _ ω => ω) (by fun_prop)).indepFun_set B C d
      (by fun_prop)
  rw [← law_dom μ A, Measure.map_map (by unfold rest; fun_prop) (by fun_prop),
    ← law_dom μ B, ← law_dom μ C]
  exact hi.map_prod_eq_prod_map_map (by unfold rest; fun_prop) (by unfold rest; fun_prop)

end Product

theorem measure_section {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [SFinite ν] {S : Set (Y × Z)} (hs : MeasurableSet S) :
    MeasurableSet {x | ¬ ν {y | (x,y) ∈ S} = 0} ∧
      (μ.prod ν S = 0 ↔ μ {x | ¬ ν {y | (x,y) ∈ S} = 0} = 0) :=
  ⟨((measurable_measure_prodMk_left (ν := ν) hs) (measurableSet_singleton 0)).compl,
    (Measure.measure_prod_null hs).trans ae_iff⟩

/-- In the completion one first takes a literal Borel subset of full relative measure. -/
theorem measure_approx {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Set Y} (hs : NullMeasurableSet S μ) :
    ∃ W : ℕ → Set Y, (∀ i, IsGδ (W i) ∧ W i ⊆ S) ∧ μ (S \ ⋃ i, W i) = 0 := by
  obtain ⟨T,hTS,hT,he⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨ε, -, hp, hlim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose W hw hc hb using fun i =>
    hT.exists_isCompact_sdiff_lt (measure_ne_top μ T) (hp i).1.ne'
  refine ⟨W, fun i => ⟨(hc i).isClosed.isGδ, (hw i).trans hTS⟩, ?_⟩
  refine (measure_congr (he.symm.diff (show (⋃ i, W i) =ᵐ[μ] ⋃ i, W i from .rfl))).trans ?_
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim fun i => ?_)
  exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion W i))).trans (hb i).le

#print axioms law_dom
#print axioms law_all
#print axioms law_single
#print axioms law_rest
#print axioms law_split
#print axioms measure_section
#print axioms measure_approx

end FD
