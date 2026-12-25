import MeasureGeometry

/-! §11.9.8, lines 46–49. Remove the countable-type part before using the
weight bound. The two generator predicates below are the literal expansion of
AbsoluteMeasuredGenerators in PrintedCompactBanachMaharamMonotonicity. -/

open MeasureTheory MeasurableSpace Set
open InvariantsAndUniversality.MeasureGeometry

namespace DP45

/-- The complement of the essential union of the countable-type parts is
positive and has no positive countable-type restriction. -/
theorem exists_uncountable_type_piece {H : Type*} [MeasurableSpace H]
    (μ : Measure H) [IsFiniteMeasure μ]
    (hμ : ¬ ∃ S : Set (Set H), S.Countable ∧
      ((∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set H, MeasurableSet A →
        ∃ B : Set H, MeasurableSet[generateFrom S] B ∧ A =ᵐ[μ] B)) :
    ∃ D : Set H, MeasurableSet D ∧ μ D ≠ 0 ∧
      ∀ E : Set H, MeasurableSet E → E ⊆ D → μ E ≠ 0 →
        ¬ ∃ S : Set (Set H), S.Countable ∧
          ((∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set H, MeasurableSet A →
            ∃ B : Set H, MeasurableSet[generateFrom S] B ∧ A =ᵐ[μ.restrict E] B) := by
  classical
  let I := {E : Set H // MeasurableSet E ∧ ∃ S : Set (Set H), S.Countable ∧
    ((∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set H, MeasurableSet A →
      ∃ B : Set H, MeasurableSet[generateFrom S] B ∧ A =ᵐ[μ.restrict E] B)}
  let V : I → Set H := Subtype.val
  have hm (i : I) : MeasurableSet (V i) := i.property.1
  obtain ⟨J, hJ, hcov⟩ := finiteMeasure_countable_essential_cover μ V hm
  have : Countable J := hJ.to_subtype
  let U := ⋃ j : J, V j.val
  have hU : MeasurableSet U := MeasurableSet.iUnion fun j : J => hm j.val
  refine ⟨Uᶜ, hU.compl, ?_, ?_⟩
  · intro hnull
    apply hμ
    choose S hc hs using fun j : J => j.val.property.2
    -- Add each piece to its own generators so representatives can be cut back.
    let T := ⋃ j : J, insert (V j.val) (S j)
    refine ⟨T, countable_iUnion (fun j => (hc j).insert _), ?_, ?_⟩
    · intro W hW
      obtain ⟨j, hj⟩ := mem_iUnion.mp hW
      rcases mem_insert_iff.mp hj with rfl | hj
      · exact hm j.val
      · exact (hs j).1 W hj
    intro A hA
    choose B hB heq using fun j : J => (hs j).2 A hA
    refine ⟨⋃ j : J, V j.val ∩ B j, MeasurableSet.iUnion ?_, ?_⟩
    · intro j
      have hj : insert (V j.val) (S j) ⊆ T :=
        subset_iUnion (fun k : J => insert (V k.val) (S k)) j
      have hsT : S j ⊆ T := (subset_insert _ _).trans hj
      exact (measurableSet_generateFrom (hj (mem_insert _ _))).inter
        (generateFrom_mono hsT _ (hB j))
    · have hfull : ∀ᵐ x ∂μ, x ∈ U := ae_iff.mpr hnull
      have hloc (j : J) : ∀ᵐ x ∂μ, x ∈ V j.val → A x = B j x :=
        (ae_restrict_iff' (hm j.val)).mp (heq j)
      filter_upwards [hfull, ae_all_iff.mpr hloc] with x hx hrep
      apply propext
      constructor
      · intro hAx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j, hj, (Iff.of_eq (hrep j hj)).mp hAx⟩
      · intro hw
        obtain ⟨j, hj, hb⟩ := mem_iUnion.mp hw
        exact (Iff.of_eq (hrep j hj)).mpr hb
  · intro E hE hsub hpos hgen
    let i : I := ⟨E, hE, hgen⟩
    have hEU : E ⊆ V i \ U := fun _ hx => ⟨hx, hsub hx⟩
    exact hpos (measure_mono_null hEU (hcov i))

#print axioms exists_uncountable_type_piece

end DP45
