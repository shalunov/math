module
public import IU1183Zero
@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open MarkedMatching
universe u
structure LabelFn (X J : Type*) [MeasurableSpace X] where
  val : X → J
  countable : (range val).Countable
  fiber : ∀ j, MeasurableSet {x | val x = j}

variable {X J : Type*} [MeasurableSpace X]

theorem LabelFn.meas_ne (f g : LabelFn X J) : MeasurableSet {x | f.val x ≠ g.val x} := by
  have h : {x | f.val x = g.val x} =
      ⋃ j ∈ range f.val, ({x | f.val x = j} ∩ {x | g.val x = j}) := by
    ext x
    constructor
    · intro e
      exact mem_iUnion₂.mpr ⟨_,mem_range_self x,rfl,Eq.symm e⟩
    · intro h
      obtain ⟨j,_,a,b⟩ := mem_iUnion₂.mp h
      exact (show f.val x = j from a).trans (Eq.symm b)
  exact (show MeasurableSet {x | f.val x = g.val x} from h.symm ▸
    MeasurableSet.biUnion f.countable (fun j _ => (f.fiber j).inter (g.fiber j))).compl

abbrev Choices (μ : Measure X) (b : X → Cardinal.{u}) :=
  {f : LabelFn X CanonicalCardinalSlot.{u} // ∀ᵐ x ∂μ, (f.val x).1 = b x}

abbrev Active (μ : Measure X) (b : X → Cardinal.{u}) :=
  {a : Cardinal.{u} // μ {x | b x = a} ≠ 0 ∧ 0 < a}

abbrev Roster (μ : Measure X) (b : X → Cardinal.{u}) :=
  (i : Active μ b) → LabelFn X i.1.ord.ToType

end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
