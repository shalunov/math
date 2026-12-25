import Manthe.Cone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Choose

open Set Function MeasureTheory Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

theorem reconstructedRawTagged_nativeBorelRealConstantOnOrdinaryCone
    (det : BorelBinaryDeterminacy) (K : Cantor → ℝ) (hK : Measurable K)
    (hInv : ∀ x y, actualTapeDegreeSame x y → K x = K y) :
    ∃ b : Cantor, ∃ c : ℝ, ∀ x : Cantor, physicalTapeReducesTo b x → K x = c := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let U (i : ℕ) : Set Cantor := {x | K x < (q i : ℝ)}
  have hU (i : ℕ) : MeasurableSet (U i) := by
    change MeasurableSet (K ⁻¹' Iio (q i : ℝ))
    exact hK measurableSet_Iio
  have hUI (i : ℕ) (x y : Cantor) (h : actualTapeDegreeSame x y) :
      x ∈ U i ↔ y ∈ U i := by
    change K x < (q i : ℝ) ↔ K y < (q i : ℝ)
    rw [hInv x y h]
  have hEach (i : ℕ) : ∃ d : Cantor, ∀ x y : Cantor,
      physicalTapeReducesTo d x → physicalTapeReducesTo d y → (x ∈ U i ↔ y ∈ U i) := by
    rcases native_borel_cone_dichotomy_of_borel_binary_determinacy det (U i) (hU i) (hUI i)
      with ⟨d,hd⟩ | ⟨d,hd⟩
    · exact ⟨d, fun x y hx hy => ⟨fun _ => hd y hy, fun _ => hd x hx⟩⟩
    · exact ⟨d, fun x y hx hy => ⟨fun h => (hd x hx h).elim, fun h => (hd y hy h).elim⟩⟩
  choose d hSide using hEach
  let b := countableTapeJoin d
  have hJoin (i : ℕ) : physicalTapeReducesTo (d i) b :=
    nativeTapeLe_countableTapeJoin d i
  have hSame (i : ℕ) (x : Cantor) (hx : physicalTapeReducesTo b x) :
      K x < (q i : ℝ) ↔ K b < (q i : ℝ) :=
    hSide i x b (physicalTapeReducesTo_trans (hJoin i) hx) (hJoin i)
  refine ⟨b,K b, fun x hx => le_antisymm ?_ ?_⟩
  · by_contra! hn
    obtain ⟨u, hLeft, hRight⟩ := exists_rat_btwn hn
    obtain ⟨i,rfl⟩ := hq u
    exact (not_lt_of_ge hRight.le) ((hSame i x hx).mpr hLeft)
  · by_contra! hn
    obtain ⟨u, hLeft, hRight⟩ := exists_rat_btwn hn
    obtain ⟨i,rfl⟩ := hq u
    exact (not_lt_of_ge hRight.le) ((hSame i x hx).mp hLeft)

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.reconstructedRawTagged_nativeBorelRealConstantOnOrdinaryCone
