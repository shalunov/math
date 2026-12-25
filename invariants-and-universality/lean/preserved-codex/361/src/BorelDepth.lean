import Coding
import Depth

namespace SingleRows
open FirstOrder

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {X : Type*} [MeasurableSpace X]
  {M N : X → L.Structure ℕ}

/-- At each countable depth, both extension directions are countable Borel tests. -/
theorem agree_borel (m : Reading M) (n : Reading N) (ξ : Ordinal.{0})
    (hξ : (Set.Iic ξ).Countable) (s : Node) :
    MeasurableSet {x | Agree (M x) (N x) ξ s} := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind ξ ih =>
    let : Countable (Set.Iio ξ) := (hξ.mono Set.Iio_subset_Iic_self).to_subtype
    have lower (η : Set.Iio ξ) (t : Node) :
        Measurable fun x => Agree (M x) (N x) η.val t :=
      measurableSet_setOfPred.mp
        (ih η.val η.property (hξ.mono (Set.Iic_subset_Iic.mpr η.property.le)) t)
    simp only [agree_iff _ _ ξ]
    exact (atomic_borel m n s).inter (Measurable.forall fun η =>
      Measurable.and (.forall fun x => .exists fun y => lower η ((x, y) :: s))
        (.forall fun y => .exists fun x => lower η ((x, y) :: s))).setOf

theorem tables_agree_borel (ξ : Ordinal.{0}) (hξ : (Set.Iic ξ).Countable) (s : Node) :
    MeasurableSet {p : Table L × Table L |
      Agree ((tables L).symm p.1) ((tables L).symm p.2) ξ s} :=
  agree_borel (read_table measurable_fst) (read_table measurable_snd) ξ hξ s

end SingleRows
