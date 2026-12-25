import Forward.EveryCone
import Obstruction
import Manthe.Palette

/-! The printed nonreduction on the original tagged domain. Its reflecting
map comes from the two actual arithmetic arrows and one constant Borel
palette on a cone. The weak ordinary readout is not asked to reflect. -/

open Set Function MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper

namespace InvariantsUniversality.SmoothFiber9416

theorem rawTagged9416_not_base_times_equality
    (cofinal : actualSteiferRangeCofinality) (det : BorelBinaryDeterminacy) :
    ¬ ∃ f : RawTagged9416Domain → Tape × ℝ, Measurable f ∧
      ∀ p q, rawTagged9416Rel p q ↔
        actualTapeDegreeSame (f p).1 (f q).1 ∧ (f p).2 = (f q).2 := by
  rintro ⟨f, mf, hf⟩
  let main : FreeTwoNames → RawTagged9416Domain := fun x => (x, 0)
  have mm : Measurable main := measurable_id.prodMk measurable_const
  have hMain (x y : FreeTwoNames) :
      rawTagged9416Rel (main x) (main y) ↔ freeTwoShiftOrbit x y := by
    change (freeTwoShiftOrbit x y ∧ (0 : ℕ) = 0) ↔ freeTwoShiftOrbit x y
    exact ⟨And.left, fun h => ⟨h, rfl⟩⟩
  let C : FreeTwoNames → ℝ := fun x => (f (main x)).2
  have mC : Measurable C := measurable_snd.comp (mf.comp mm)
  have hC (x y : FreeTwoNames) (h : freeTwoShiftOrbit x y) : C x = C y :=
    ((hf (main x) (main y)).mp ((hMain x y).mpr h)).2
  obtain ⟨g, mg, hg⟩ := actualCBER_to_binary_F2_from_literal_LN
    (X := Tape) (finiteJumpEq exactNativeJump)
    actualArithmeticEquivalence_equivalence actualArithmeticEquivalence_borel
    actualArithmeticEquivalence_classes_countable id measurable_id Function.injective_id
  let K : Tape → ℝ := C ∘ g
  have mK : Measurable K := mC.comp mg
  have hK (x y : Tape) (h : actualTapeDegreeSame x y) : K x = K y := by
    have hA : finiteJumpEq exactNativeJump x y := ⟨⟨0, h.1⟩, ⟨0, h.2⟩⟩
    exact hC (g x) (g y) ((hg x y).mp hA)
  obtain ⟨b, c, hb⟩ := reconstructedRawTagged_nativeBorelRealConstantOnOrdinaryCone det K mK hK
  obtain ⟨a, ma, hBase, ha⟩ := actualFreeTwoToArithmetic_on_every_native_cone b
  let r : FreeTwoNames → Tape := fun x => (f (main (g (a x)))).1
  have mr : Measurable r := measurable_fst.comp (mf.comp (mm.comp (mg.comp ma)))
  apply actualFreeTwo_not_reducible_to_nativeTuring_from_rangeCofinality cofinal det
  refine ⟨r, mr, fun x y => ?_⟩
  have hc : (f (main (g (a x)))).2 = (f (main (g (a y)))).2 := by
    change K (a x) = K (a y)
    exact (hb (a x) (hBase x)).trans (hb (a y) (hBase y)).symm
  calc
    freeTwoShiftOrbit x y ↔ finiteJumpEq exactNativeJump (a x) (a y) := ha x y
    _ ↔ freeTwoShiftOrbit (g (a x)) (g (a y)) := hg (a x) (a y)
    _ ↔ rawTagged9416Rel (main (g (a x))) (main (g (a y))) := (hMain _ _).symm
    _ ↔ actualTapeDegreeSame (r x) (r y) :=
      ⟨fun h => ((hf _ _).mp h).1, fun h => (hf _ _).mpr ⟨h, hc⟩⟩

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.rawTagged9416_not_base_times_equality
