import IU1861RowCoordinates
import IU1861RowChoiceImport

/-! InvariantChoice.tex 2031–2062 as needed for return.tex 851–855.
Use the actual public E₃ compact-choice list. The list only respects
rowwise finite changes. Membership in the field passes through the
splice because the field itself is invariant under whole-row changes. -/

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension
noncomputable section

/-- The nonempty Kσ branch of the printed argument on the original
triple-index tapes. The compact decomposition and the member list are
produced internally from the Borel graph and the section condition. -/
theorem rowF_compact_field_Haar (P : Cantor → Set FieldPoint)
    (m : MeasurableSet {p : Cantor × FieldPoint | p.2 ∈ P p.1})
    (inv : ∀ x y, rowF x y → P x = P y)
    (sec : ∀ x, (P x).Nonempty ∧ IsSigmaCompact (P x)) :
    ∃ y, ∀ᵐ x ∂JPCube.fairHaar, y ∈ P x := by
  let S := {p : Rows × FieldPoint | p.2 ∈ P (packRows1861 p.1)}
  have mS : MeasurableSet S := m.preimage (measurable_pack_1861.prodMap measurable_id)
  have iS (x y : Rows) (h : rowRelation x y) : Prod.mk x ⁻¹' S = Prod.mk y ⁻¹' S :=
    inv _ _ (pack_rows_sub_rowF h)
  obtain ⟨g,mg,sub,hi⟩ := actual_rowRelation_compact_choice mS iS
    (fun x => sec (packRows1861 x))
  let G (i : ℕ) (x : Cantor) := g (unpackRows1861 x) i
  have mG (i : ℕ) : Measurable (G i) :=
    (measurable_pi_apply i).comp (mg.comp measurable_unpack_1861)
  have valid (x : Cantor) (i : ℕ) : G i x ∈ P x := by
    have e : G i x ∈ P (packRows1861 (unpackRows1861 x)) := sub (unpackRows1861 x) i
    rwa [pack_unpack_1861] at e
  have rows (x y : Cantor) (h : ∀ n, {i : ℕ | jpRow i = n ∧ i ∈ bitsDiff x y}.Finite) :
      range (fun k => G k x) = range (fun k => G k y) :=
    hi (unpackRows1861 x) (unpackRows1861 y) fun n => (row_finite_iff_1861 x y n).mp (h n)
  exact haar_list_splice P m (fun n x y => inv _ _ (splice_sub_rowF n x y)) G mG valid rows

theorem MixedField.compact_fixed {s : PrimeStageData} (Q : MixedField s) (h : ∀ x, Q.piece x = 2) :
    ∃ y, ∀ᵐ x ∂JPCube.fairHaar, y ∈ Q.P x :=
  rowF_compact_field_Haar Q.P Q.graph Q.rows (fun x => Q.piece_compact (h x))

end
#print axioms rowF_compact_field_Haar
#print axioms MixedField.compact_fixed
end InvariantsUniversality.PrimeExtension
