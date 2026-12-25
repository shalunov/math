import IU981Upper
import IU981Law
import IU981Field

/-! Theorem 9.8.1. Simultaneous hardness with fixed code and fixed law.
The range contains only valid instances, also at negative inputs. -/

namespace InvariantsUniversality.DoubleLarge
open Set Function Filter MeasureTheory
open CompactIncompatibility.TreeLower CompactRandomChoice
open scoped Classical

/-- A single Borel code for eventual equality on the numbered row spaces. -/
def NamesTail (e : B) : Prop :=
  ∃ h : rawValid (interpretTags gateTag e),
    decodeRoot gateBase (interpretTags gateTag e) h = {p : B × B | eventual p.1 p.2}

theorem name_tail : ∃ e, NamesTail e := by
  obtain ⟨c,hc,he⟩ := hasGateCode _ eventual_borel
  refine ⟨packGate c,?_⟩
  unfold NamesTail
  rw [packGate_interpret]
  exact ⟨hc,he⟩

theorem relation_large {μ : ProbabilityMeasure B}
    (hμ : ∀ s, IsMeagre {y | Catches s y} ∧ (μ : Measure B) {y | Catches s y} = 0)
    (T : Family) (hT : Continuous T) (a : B) :
    Large μ {q : B × B | (a,q) ∈ relation T} := by
  intro s
  let V := {y : B | (a,s,y) ∈ relation T}
  have hV : MeasurableSet V := (relation_gdelta T hT).measurableSet.preimage
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hsub : {y | Catches s y}ᶜ ⊆ V := fun _ h => Or.inl h
  exact ⟨mem_of_superset (hμ s).1 hsub,
    (prob_compl_eq_zero_iff hV).mp (measure_mono_null (compl_subset_comm.mp hsub)
      (hμ s).2)⟩

theorem good_pair {e r : B} (he : NamesTail e) {T : Family} (a : B)
    (hr : rawValid (interpretTags gateTag r))
    (hR : decodeRoot gateBase (interpretTags gateTag r) hr =
      {q : B × B | (a,q) ∈ relation T}) :
    (e,r) ∈ WellFormed ∧ equivOf (e,r) = eventual ∧
      setOfCode (e,r) = {q : B × B | (a,q) ∈ relation T} := by
  obtain ⟨he,heq⟩ := he
  have hE (x y : B) : (x,y) ∈ decodeAt gateBase (interpretTags gateTag e) [] he ↔
      eventual x y := Set.ext_iff.mp heq (x,y)
  have hP (x y : B) : (x,y) ∈ decodeAt gateBase (interpretTags gateTag r) [] hr ↔
      (a,x,y) ∈ relation T := Set.ext_iff.mp hR (x,y)
  have hw : (e,r) ∈ WellFormed := by
    refine ⟨he,hr,?_,?_⟩
    · change Equivalence (fun x y => (x,y) ∈ decodeAt gateBase (interpretTags gateTag e) [] he)
      simp only [hE]
      exact eventual.iseqv
    · intro s t y h
      exact (hP s y).trans ((relation_inv T a s t y ((hE s t).mp h)).trans (hP t y).symm)
  refine ⟨hw,?_,?_⟩
  · unfold equivOf actualPairSetoid
    rw [dite_eq_left hw]
    exact Setoid.ext (fun x y => hE x y)
  · ext q
    exact (truthPositive_iff gateBase hr q).trans (Set.ext_iff.mp hR q)

def HardOnGoodCodes (μ : ProbabilityMeasure B) (e : B) : Prop :=
  ∀ S : Set B, SigmaTwo S → ∃ f : B → B, Continuous f ∧
    ∀ a, Admissible μ (e,f a) ∧ equivOf (e,f a) = eventual ∧
      (a ∈ S ↔ HasInvariantStrictChoice eventual (setOfCode (e,f a)))

theorem hard_on_good_codes {μ : ProbabilityMeasure B} {e : B} (he : NamesTail e)
    (hμ : ∀ s, IsMeagre {y | Catches s y} ∧ (μ : Measure B) {y | Catches s y} = 0) :
    HardOnGoodCodes μ e := by
  intro S hS
  obtain ⟨T,hT,_,hA⟩ := tree_family hS
  obtain ⟨g,hg,hg'⟩ := name_joint (relation T) (relation_gdelta T hT)
  obtain ⟨r,hr,hr'⟩ := raw_field
  refine ⟨r ∘ g,hr.comp hg,fun a => ?_⟩
  obtain ⟨hv,hv'⟩ := hr' (g a)
  obtain ⟨hw,hE,hP⟩ := good_pair he a hv (hv'.trans (hg' a))
  refine ⟨⟨hw,?_,?_⟩,hE,?_⟩
  · exact (hP.trans (hg' a).symm).symm ▸ field_gdelta (g a)
  · exact hP.symm ▸ relation_large hμ T hT a
  · rw [comp_apply,hP]
    exact (hA a).trans (choice_iff_empty T a).symm

#print axioms hard_on_good_codes
end InvariantsUniversality.DoubleLarge
