import EventualEquality251
import IU254IdealField

open InvariantsUniversality.LeastSupports.IdealField
  (SigmaIdealField printed_254_oneColumn printed_254_nat)

namespace LS.IdealPrime.Transport251

variable {L Y : Type} {I : CellBase L → Set (Set Y)}

theorem sigma254 (h : ∀ x, ProperSigma (I x)) : SigmaIdealField I where
  empty x := (h x).1
  down x _ _ hab := (h x).2.1 hab
  unions x := (h x).2.2.1

theorem ccc254 [MeasurableSpace Y] (h : ∀ x, ProperSigma (I x))
    (hc : ∀ x, BorelCCC (I x)) (x : CellBase L) :
    InvariantsUniversality.LeastSupports.IdealField.BorelCCC I x := by
  intro S hs hd
  apply hc x S hs
  intro a ha b hb hne
  have hab : Disjoint a b := hd ha hb hne
  rw [Set.disjoint_iff_inter_eq_empty.mp hab]
  exact (h x).1

/-- Least-Supports, Theorem 2.5.1 (ls:idealprime). -/
theorem printed_251 [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : Setoid Y} (h : Idealistic F) : EventualEquality F := by
  refine eventual_equality_of_254 (L := LS.OneColumn) ?_ ?_ h
  · intro Z _ _ _ _ K hi hp hc hb R hr hs
    exact printed_254_oneColumn K (sigma254 hi) hp (ccc254 hi hc) hb R hr hs
  · intro Z _ _ _ _ K hi hp hc hb R hr hs
    exact printed_254_nat K (sigma254 hi) hp (ccc254 hi hc) hb R hr hs

end LS.IdealPrime.Transport251
