import Mathlib.MeasureTheory.Constructions.Polish.Basic
import IUGregoryFragmentRecords

open Set Function MeasureTheory
open scoped Classical

universe u

namespace InvariantsUniversality.GregoryFragment

theorem elementaryOn_refl (P : Fragment) (S : Set Cantor) : ElementaryOn P S S := by
  refine ⟨Subset.rfl,?_⟩
  intro n l t
  rfl

theorem taggedRange_iff_elementaryOn (P : Fragment) (x y : ValueList) :
    range (taggedRange P x) ⊆ range (taggedRange P y) ↔
      ElementaryOn P (range x) (range y) := by
  constructor
  · intro h
    have ev (n : ℕ) (t : Fin n → ℕ) : ∃ q : Fin n → ℕ,
        ∀ j, recordRead P x t j = recordRead P y q j := by
      obtain ⟨i, hi⟩ := assignment_surj ⟨n,t⟩
      obtain ⟨j,hj⟩ := h (mem_range_self i)
      have hr : record P x ⟨n,t⟩ = record P y (assignment j) := by
        rw [← hi]
        exact hj.symm
      generalize hm : assignment j = a at hr
      obtain ⟨m,q⟩ := a
      obtain ⟨he, htest⟩ := (record_eq_iff P x y t q).mp hr
      subst m
      exact ⟨q,htest⟩
    have hSub : range x ⊆ range y := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨q,hq⟩ := ev 1 (fun _ => i)
      exact ⟨q 0,(congrFun (record_tuple_eq P x y _ _ hq) 0).symm⟩
    refine ⟨hSub,?_⟩
    intro n l t
    have hex (i : Fin n) : ∃ j, listInto x j = t i := listInto_surj x (t i)
    choose u hu using hex
    obtain ⟨v,hv⟩ := ev n u
    have htu : listInto x ∘ u = t := funext hu
    have htv : listInto y ∘ v = oldInclusion hSub ∘ t := by
      funext i
      apply Subtype.ext
      change y (v i) = (t i).val
      rw [← hu i]
      exact (congrFun (record_tuple_eq P x y u v hv) i).symm
    simpa only [htu, htv] using record_realize_iff P x y u v hv l
  · rintro ⟨hSub,hpres⟩ _ ⟨i,rfl⟩
    generalize hi : assignment i = a
    obtain ⟨n,u⟩ := a
    have hex (j : Fin n) : ∃ k, listInto y k = oldInclusion hSub (listInto x (u j)) :=
      listInto_surj y _
    choose v hv using hex
    obtain ⟨j,hj⟩ := assignment_surj ⟨n,v⟩
    refine ⟨j,?_⟩
    change record P y (assignment j) = record P x (assignment i)
    rw [hj,hi]
    apply Eq.symm
    refine (record_eq_iff P x y u v).mpr ⟨rfl,?_⟩
    intro b
    rcases b with m | ⟨d,k⟩ | l
    · rfl
    · by_cases hh : d < n
      · simp only [recordRead, dite_eq_left hh]
        exact (congrFun (congrArg Subtype.val (hv ⟨d,hh⟩)) k).symm
      · simp only [recordRead, dite_eq_right hh]
    · have he : listInto y ∘ v = oldInclusion hSub ∘ (listInto x ∘ u) := funext hv
      have hh := hpres n l (listInto x ∘ u)
      rw [← he, ← indexedRealize_listInto, ← indexedRealize_listInto] at hh
      simp only [recordRead]
      exact congrArg (fun p : Prop => decide p) (propext hh)

theorem taggedRange_eq_iff (P : Fragment) (x y : ValueList) :
    range (taggedRange P x) = range (taggedRange P y) ↔ range x = range y := by
  constructor
  · intro h
    refine Subset.antisymm ?_ ?_
    · exact ((taggedRange_iff_elementaryOn P x y).mp h.le).choose
    · exact ((taggedRange_iff_elementaryOn P y x).mp h.ge).choose
  · intro h
    refine Subset.antisymm ((taggedRange_iff_elementaryOn P x y).mpr ?_)
      ((taggedRange_iff_elementaryOn P y x).mpr ?_)
    · rw [h]
      exact elementaryOn_refl _ _
    · rw [h]
      exact elementaryOn_refl _ _

/-- The checked last step of (2)→(3): if a particular countable
fragment rules out proper elementary inclusion among the actual
ranges, the tuple+type construction is a Borel antichain reduction
with analytic image. The existence of that fragment is not assumed
to have been proved here. -/
theorem antichain_from_no_proper_elementaryOn {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X]
    (F : X → X → Prop) (g : X → ValueList) (hg : Measurable g)
    (red : ∀ x y, F x y ↔ range (g x) = range (g y))
    (P : Fragment)
    (forbid : ∀ x y, ElementaryOn P (range (g x)) (range (g y)) →
      range (g x) = range (g y)) :
    ∃ f : X → ValueList, Measurable f ∧ AnalyticSet (range f) ∧
      (∀ x y, F x y ↔ range (f x) = range (f y)) ∧
      ∀ x y, range (f x) ⊆ range (f y) → F x y := by
  have hf : Measurable (taggedRange P ∘ g) := (taggedRange_measurable P).comp hg
  refine ⟨taggedRange P ∘ g,hf,?_,?_,?_⟩
  · rw [← image_univ]
    exact MeasurableSet.univ.analyticSet_image hf
  · exact fun x y => (red x y).trans (taggedRange_eq_iff P (g x) (g y)).symm
  · intro x y h
    exact (red x y).mpr (forbid x y ((taggedRange_iff_elementaryOn P (g x) (g y)).mp h))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.taggedRange_iff_elementaryOn
#print axioms InvariantsUniversality.GregoryFragment.taggedRange_eq_iff
#print axioms InvariantsUniversality.GregoryFragment.antichain_from_no_proper_elementaryOn
