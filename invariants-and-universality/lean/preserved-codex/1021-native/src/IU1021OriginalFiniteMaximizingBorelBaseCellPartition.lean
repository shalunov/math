module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Basic

@[expose] public section
open MeasureTheory Set

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z I : Type*} [MeasurableSpace Z] [Fintype I] [LinearOrder I]

/-- Choose the first available highest-scoring label. The sets are
subsets of the given literal representatives; ties do not cause
overlapping normalization pieces. -/
def originalMaximizingBaseCell1021 (A : I → Set Z) (c : I → ℝ) (i : I) : Set Z :=
  A i \ ⋃ j, if c i < c j ∨ (c i = c j ∧ j < i) then A j else ∅

omit [MeasurableSpace Z] [Fintype I] in
theorem mem_originalMaximizingBaseCell_iff_1021
    (A : I → Set Z) (c : I → ℝ) (i : I) (z : Z) :
    z ∈ originalMaximizingBaseCell1021 A c i ↔
      z ∈ A i ∧ ∀ j, z ∈ A j → c j ≤ c i ∧ (c j = c i → i ≤ j) := by
  constructor
  · rintro ⟨hz,hNot⟩
    refine ⟨hz,fun j hj => ?_⟩
    have hBlock : ¬ (c i < c j ∨ (c i = c j ∧ j < i)) := by
      intro h
      apply hNot
      apply mem_iUnion.mpr
      exact ⟨j,by rwa [ite_eq_left h]⟩
    exact ⟨le_of_not_gt (fun h => hBlock (Or.inl h)),fun heq =>
      le_of_not_gt (fun h => hBlock (Or.inr ⟨heq.symm,h⟩))⟩
  · rintro ⟨hz,hMax⟩
    refine ⟨hz,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hp : c i < c j ∨ (c i = c j ∧ j < i)
    · rw [ite_eq_left hp] at hj
      rcases hp with hlt|⟨heq,hlt⟩
      · exact (not_lt_of_ge (hMax j hj).1) hlt
      · exact (not_lt_of_ge ((hMax j hj).2 heq.symm)) hlt
    · rw [ite_eq_right hp] at hj
      exact hj

theorem originalMaximizingBaseCell_measurable_1021
    (A : I → Set Z) (hA : ∀ i, MeasurableSet (A i)) (c : I → ℝ) (i : I) :
    MeasurableSet (originalMaximizingBaseCell1021 A c i) := by
  refine (hA i).diff (MeasurableSet.iUnion fun j => ?_)
  split
  · exact hA j
  · exact MeasurableSet.empty

omit [MeasurableSpace Z] [Fintype I] in
theorem originalMaximizingBaseCell_pairwise_1021 (A : I → Set Z) (c : I → ℝ) :
    (Set.univ : Set I).PairwiseDisjoint (originalMaximizingBaseCell1021 A c) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨hiA,hiMax⟩ := (mem_originalMaximizingBaseCell_iff_1021 A c i z).mp hi
  obtain ⟨hjA,hjMax⟩ := (mem_originalMaximizingBaseCell_iff_1021 A c j z).mp hj
  have heq : c j = c i := ((hiMax j hjA).1).antisymm ((hjMax i hiA).1)
  exact hij (((hiMax j hjA).2 heq).antisymm ((hjMax i hiA).2 heq.symm))

omit [MeasurableSpace Z] in
theorem iUnion_originalMaximizingBaseCell_1021 (A : I → Set Z) (c : I → ℝ) :
    (⋃ i, originalMaximizingBaseCell1021 A c i) = ⋃ i, A i := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,((mem_originalMaximizingBaseCell_iff_1021 A c i z).mp hi).1⟩
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    let s := Finset.univ.filter (fun i => z ∈ A i)
    have hm (i : I) : i ∈ s ↔ z ∈ A i := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    have hs : s.Nonempty := ⟨j,(hm j).mpr hj⟩
    obtain ⟨k,hk,hMax⟩ := s.exists_max_image c hs
    let s' := s.filter (fun i => c i = c k)
    have hs' : s'.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
    let i := s'.min' hs'
    have hi : i ∈ s' := Finset.min'_mem _ _
    obtain ⟨hiS,hiMax⟩ := Finset.mem_filter.mp hi
    refine mem_iUnion.mpr ⟨i,(mem_originalMaximizingBaseCell_iff_1021 A c i z).mpr ?_⟩
    refine ⟨(hm i).mp hiS,fun j' hj' => ?_⟩
    have hj'S : j' ∈ s := (hm j').mpr hj'
    refine ⟨(hMax j' hj'S).trans_eq hiMax.symm,fun heq => ?_⟩
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj'S,heq.trans hiMax⟩)

end

end InvariantsUniversality.InvariantChoice.Concentration1021
