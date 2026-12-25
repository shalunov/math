import IU991Typical
import IU991Base

/-! Theorem 9.9.1, Source/InvariantChoice.tex 2440–2456 and 2485–2489.
The sum over common isomorphism types counts a disjoint union. It
accounts for the entire matching event exactly when the complement
inside that event is null. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott
open scoped Function

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

theorem typeCell_null (ν : Measure X) [IsFiniteMeasure ν] {A : X → Diagram}
    (ha : Measurable A) (c : IsoType) : NullMeasurableSet (typeCell A c) ν := by
  induction c using Quotient.inductionOn with
  | _ M =>
    have he : typeCell A (typeOfDiagram M) = {x | Isomorphic (A x) M} := by
      ext x
      exact same_type
    exact he.symm ▸ iso_null ν ha (measurable_const (a := M))

theorem mass_iff_common (π : Measure (X × Y)) [IsFiniteMeasure π]
    {A : X → Diagram} {B : Y → Diagram} (ha : Measurable A) (hb : Measurable B) :
    (π (matchSet A B) = ∑' c : commonTypes π A B, π (typeRect A B c.val)) ↔
      ∀ᵐ p ∂π, p ∈ matchSet A B → typeOfDiagram (A p.1) ∈ commonTypes π A B := by
  have pos : {c | 0 < π.fst (typeCell A c)}.Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion₀ (typeCell_null π.fst ha)
    intro c d h
    apply Disjoint.aedisjoint
    exact disjoint_left.mpr fun x hx hy =>
      h ((show typeOfDiagram (A x) = c from hx).symm.trans hy)
  have hcnt : (commonTypes π A B).Countable := pos.mono fun _ h => h.1
  let : Countable (commonTypes π A B) := hcnt.to_subtype
  let R (c : commonTypes π A B) := typeRect A B c.val
  have hR (c : commonTypes π A B) : NullMeasurableSet (R c) π :=
    (typeCell_null π (ha.comp measurable_fst) c.val).inter
      (typeCell_null π (hb.comp measurable_snd) c.val)
  have hd : Pairwise (AEDisjoint π on R) := by
    intro c d h
    apply Disjoint.aedisjoint
    exact disjoint_left.mpr fun p hp hq =>
      h (Subtype.ext ((show typeOfDiagram (A p.1) = c.val from hp.1).symm.trans hq.1))
  have sub : (⋃ c, R c) ⊆ matchSet A B := by
    rintro p hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    exact same_type.mp ((show typeOfDiagram (A p.1) = c.val from hc.1).trans
      (show typeOfDiagram (B p.2) = c.val from hc.2).symm)
  rw [← measure_iUnion₀ hd hR]
  constructor
  · intro h
    have he := ae_eq_of_subset_of_measure_ge sub h.le (NullMeasurableSet.iUnion hR)
      (measure_ne_top π _)
    filter_upwards [he.mem_iff] with p hp
    intro hm
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hp.mpr hm)
    rw [show typeOfDiagram (A p.1) = c.val from hc.1]
    exact c.property
  · intro h
    apply measure_congr
    filter_upwards [h] with p hp
    refine propext ⟨fun hm => ?_, fun hR => sub hR⟩
    exact mem_iUnion.mpr ⟨⟨_,hp hm⟩, rfl, (same_type.mpr hm).symm⟩

#print axioms mass_iff_common

end InvariantsUniversality.StructuralCollision
