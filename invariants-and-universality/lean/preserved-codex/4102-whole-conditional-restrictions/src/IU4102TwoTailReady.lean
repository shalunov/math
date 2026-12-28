import IU4102HighLift
import IU4102TriangleTransport
import IU4102ThreeTestObstruction
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Holding both prefixes fixed, a residual set of fresh joint tails
admits a passing realization. -/
def TwoTailReady (w a X p u v l h V₀ V₁ D Y Z : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ r x y M N A B,
    Passes w T r → val u r x → val v r y → val p x M → val p y N →
    A ∈ X → B ∈ X → RawBelow Y A l → RawBelow Z B h →
    RawAfter a M A l → RawAfter a N B h →
    ∃ s, maps s w w ∧ Passes w D s ∧ val V₀ s A ∧ val V₁ s B

def TwoReadyEdge (w a L W X p u v l h V₀ V₁ D D₀ D₁ : V) : Prop :=
  ∃ U₀ U₁ Y₀ Y₁ A B, DiagramMove w a L W U₀ D₀ Y₀ ∧ DiagramMove w a L W U₁ D₁ Y₁ ∧
    A ∈ X ∧ B ∈ X ∧ RawBelow Y₀ A l ∧ RawBelow Y₁ B h ∧ TwoTailReady w a X p u v l h V₀ V₁ D A B

end IU4102.Native
