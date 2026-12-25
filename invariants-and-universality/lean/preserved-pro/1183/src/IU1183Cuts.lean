module
public import IU1183Partition
@[expose] public section

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set

/-- Restrict a source law along a base set. -/
def cutRow {S X I : Type*} [MeasurableSpace S] [MeasurableSpace X] {G : I → Measure S}
    (u : SourcePositiveL1 G) (p : S → X) (E : Set X) : SourcePositiveL1 G := by
  let := u.2.1
  exact ⟨u.1.restrict (p ⁻¹' E), inferInstance, u.2.2.mono Measure.restrict_le_self⟩

/-- The very same marked equivalence commutes with every measurable base cut. -/
theorem coordinate_cut {S X I J : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {p : S → X} (hp : Measurable p)
    {G : I → Measure S} [∀ i, IsFiniteMeasure (G i)]
    {R : J → Measure X} [∀ j, IsFiniteMeasure (R j)]
    (L : MarkedPositiveCoordinates (Z := fun _ : J => X) G R p (fun _ => id))
    (u : SourcePositiveL1 G) {E : Set X} (hE : MeasurableSet E) (j : J) :
    (L.equiv (cutRow u p E)).1 j = ((L.equiv u).1 j).restrict E := by
  have hsum (w : SourcePositiveL1 G) : Measure.sum (L.equiv w).1 = w.1.map p := by
    simpa only [Measure.map_id] using L.marked w
  have hnull (F : Set X) (hF : MeasurableSet F) :
      (L.equiv (cutRow u p F)).1 j Fᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp
      ((Measure.le_sum (L.equiv (cutRow u p F)).1 j Fᶜ).trans_eq ?_)
    rw [hsum]
    change (u.1.restrict (p ⁻¹' F)).map p Fᶜ = 0
    rw [← Measure.restrict_map hp hF,Measure.restrict_apply hF.compl,compl_inter_self,measure_empty]
  have hleft := Measure.restrict_add_restrict_compl (μ := (L.equiv (cutRow u p E)).1 j) hE
  rw [Measure.restrict_zero_set (hnull E hE),add_zero] at hleft
  have hright := hnull Eᶜ hE.compl
  rw [compl_compl] at hright
  have hsplit : (cutRow u p E).add (cutRow u p Eᶜ) = u := by
    apply Subtype.ext
    change u.1.restrict (p ⁻¹' E) + u.1.restrict (p ⁻¹' Eᶜ) = u.1
    rw [preimage_compl,Measure.restrict_add_restrict_compl (hp hE)]
  have hcoord := L.add (cutRow u p E) (cutRow u p Eᶜ)
  rw [hsplit] at hcoord
  rw [hcoord,Pi.add_apply,Measure.restrict_add,hleft,Measure.restrict_zero_set hright,add_zero]

#print axioms coordinate_cut
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
