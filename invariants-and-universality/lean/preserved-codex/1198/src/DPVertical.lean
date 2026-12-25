import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Dales–Plebanek, §11.9.8, second paragraph

The disjoint vertical Lebesgue laws on the unit square before taking
extreme Radon lifts. On every positive restriction, Borel generators
modulo null sets can be countable but cannot be finite.
-/

open MeasureTheory MeasurableSpace Set Cardinal
open scoped unitInterval

namespace DP45

/-- Lebesgue law on the line of first coordinate t in the unit square. -/
noncomputable def verticalLebesgue (t : I) : Measure (I × I) :=
  (volume : Measure I).map (fun y => (t, y))

theorem verticalLebesgue_radon (t : I) :
    IsProbabilityMeasure (verticalLebesgue t) ∧ (verticalLebesgue t).Regular := by
  unfold verticalLebesgue
  exact ⟨inferInstance, inferInstance⟩

/-- Distinct vertical lines give disjoint Borel carriers. -/
theorem verticalLebesgue_singular :
    Pairwise fun s t => verticalLebesgue s ⟂ₘ verticalLebesgue t := by
  intro s t hst
  let V : Set (I × I) := Prod.fst ⁻¹' {t}
  have hV : MeasurableSet V := measurable_fst (measurableSet_singleton t)
  refine ⟨V, hV, ?_, ?_⟩
  · rw [verticalLebesgue, Measure.map_apply (by fun_prop) hV]
    simp [V, Set.preimage, hst]
  · rw [verticalLebesgue, Measure.map_apply (by fun_prop) hV.compl]
    simp [V, Set.preimage]

theorem verticalLebesgue_card : #(range verticalLebesgue) = 𝔠 := by
  have hinj : Function.Injective verticalLebesgue := by
    intro s t he
    by_contra hne
    have h : verticalLebesgue s ⟂ₘ verticalLebesgue t := verticalLebesgue_singular hne
    rw [he, Measure.MutuallySingular.self_iff] at h
    have := (verticalLebesgue_radon t).1
    exact IsProbabilityMeasure.ne_zero _ h
  rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_unitInterval]

/-- Every singleton has null inverse image under the vertical inclusion. -/
theorem verticalLebesgue_null_singletons (t : I) :
    NullSingletonClass (verticalLebesgue t) := by
  constructor
  intro p
  rw [verticalLebesgue, Measure.map_apply (by fun_prop) (measurableSet_singleton p)]
  exact measure_mono_null (t := {p.2}) (fun _ h => congrArg Prod.snd h) (measure_singleton _)

/-- These are the two bounds on the least cardinal of an absolute
measurable generating family, on every positive Borel restriction. -/
theorem verticalLebesgue_generators (t : I) (D : Set (I × I)) (_hD : MeasurableSet D)
    (hpos : verticalLebesgue t D ≠ 0) :
    (∃ S : Set (Set (I × I)), S.Countable ∧
      ((∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set (I × I), MeasurableSet A →
        ∃ B : Set (I × I), MeasurableSet[generateFrom S] B ∧
          A =ᵐ[(verticalLebesgue t).restrict D] B)) ∧
    ∀ S : Set (Set (I × I)),
      ((∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set (I × I), MeasurableSet A →
        ∃ B : Set (I × I), MeasurableSet[generateFrom S] B ∧
          A =ᵐ[(verticalLebesgue t).restrict D] B) → S.Infinite := by
  let G := countableGeneratingSet (I × I)
  have hG : G.Countable := countable_countableGeneratingSet
  have hB : generateFrom G = (inferInstance : MeasurableSpace (I × I)) := generateFrom_countableGeneratingSet
  have hM : ∀ V ∈ G, MeasurableSet V := fun _ h => measurableSet_countableGeneratingSet h
  constructor
  · refine ⟨G, hG, hM, fun A hA => ⟨A, ?_, Filter.EventuallyEq.rfl⟩⟩
    rwa [hB]
  intro S hgen hfin
  have : Finite S := hfin.to_subtype
  have : NullSingletonClass (verticalLebesgue t) := verticalLebesgue_null_singletons t
  let μ := (verticalLebesgue t).restrict D
  -- All the representatives for a countable separating family agree on one conull set.
  have reps : ∀ V : G, ∃ B : Set (I × I), MeasurableSet[generateFrom S] B ∧
      V.val =ᵐ[μ] B := fun V => hgen.2 _ (hM _ V.property)
  choose B hBm hBe using reps
  have : Countable G := hG.to_subtype
  let E := {x : I × I | ∀ V : G, (x ∈ V.val) = (x ∈ B V)}
  have hE : E =ᵐ[μ] univ := ae_eq_univ.mpr (ae_all_iff.mpr hBe)
  -- On E the finite pattern of memberships in S determines the point.
  let code : I × I → Set S := fun x => {V | x ∈ V.val}
  have hi : InjOn code E := by
    intro x hx y hy he
    have agree : ∀ U ∈ S, x ∈ U ↔ y ∈ U :=
      fun U hU => Set.ext_iff.mp he ⟨U, hU⟩
    have agreeG : ∀ U ∈ G, x ∈ U ↔ y ∈ U := by
      intro U hU
      exact (Iff.of_eq (hx ⟨U, hU⟩)).trans
        ((forall_generateFrom_mem_iff_mem_iff.mpr agree _ (hBm ⟨U, hU⟩)).trans
          (Iff.of_eq (hy ⟨U, hU⟩)).symm)
    have agreeAll := forall_generateFrom_mem_iff_mem_iff.mpr agreeG
    rw [hB] at agreeAll
    exact (agreeAll {y} (measurableSet_singleton y)).mpr rfl
  have hf : E.Finite := Set.Finite.of_injOn (mapsTo_univ _ _) hi finite_univ
  apply hpos
  rw [← Measure.restrict_apply_univ, ← measure_congr hE]
  exact hf.measure_zero μ

#print axioms verticalLebesgue_radon
#print axioms verticalLebesgue_singular
#print axioms verticalLebesgue_card
#print axioms verticalLebesgue_null_singletons
#print axioms verticalLebesgue_generators

end DP45
