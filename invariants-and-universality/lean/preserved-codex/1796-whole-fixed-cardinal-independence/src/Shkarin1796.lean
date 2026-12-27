import ConsistencyPair1796
import Hilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.Lower
open IU16410 Cardinal ClarksonHost

universe u

/-- Fixed-cardinal independence, printed §17.9.6 (uni:shkarin).
    The two directions for p > 2 and the group classes use the two
    actual models of one Cohen extension, with the same preserved K.
    Model existence is the consistency convention of IU16410.
    The last conjunct is unconditional at every infinite density. -/
theorem shkarin_17_9_6 :
    (IU16410.ConZFC ↔ ∃ E : CohenExtension.{0}, DecisionPair E) ∧
    (IU16410.ConZFC ↔ IU16410.Consistent (ModelSide true)) ∧
    (IU16410.ConZFC ↔ IU16410.Consistent (ModelSide false)) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson 2 H ∧
        ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
          (∃ S : Set G, Dense S ∧ #↥S ≤ κ) → RealClarkson 2 G → Nonempty (G →ₗᵢ[ℝ] H) :=
  ⟨relative_zfc_17_9_6.1, relative_zfc_17_9_6.2.1, relative_zfc_17_9_6.2.2,
    fun _ h => FixedCardinal.hilbert_host h⟩

end IU1796.Lower
