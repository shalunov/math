import IUFragment
import Mathlib.SetTheory.ZFC.Ordinal

/-!
The target language for bounded calculations on one valuation extension.
The ambient model will satisfy these operations by explicit name
constructions. The syntax is exactly that of the public ground fragment.
-/

set_option autoImplicit false
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

def isBounded : Formula → Bool
  | .eq _ _ | .mem _ _ => true
  | .conj f g | .disj f g | .imp f g | .iff f g => isBounded f && isBounded g
  | .neg f | .ball _ f | .bex _ f => isBounded f
  | .ex _ | .all _ => false

structure BoundedOps (W : ZFSet.{0}) : Prop extends GroundBase W where
  transitive : W.IsTransitive
  infinity : ZFSet.omega ∈ W
  power : ∀ x ∈ W, ∃ Y ∈ W, ∀ z ∈ W, z ∈ Y ↔ z ⊆ x
  sep : ∀ (φ : Formula), isBounded φ → ∀ (v : List ZFSet.{0}), (∀ y ∈ v, y ∈ W) →
    ∀ X ∈ W, ZFSet.sep (fun x => φ.eval W (x :: v)) X ∈ W

namespace BoundedOps

variable {W : ZFSet.{0}} (B : BoundedOps W)
include B

theorem transfer (φ : Formula) (hb : isBounded φ) (v : List ZFSet.{0}) (hv : ∀ y ∈ v, y ∈ W)
    {X : ZFSet.{0}} (hX : X ∈ W) (f : ZFSet.{0} → Prop)
    (e : ∀ x ∈ X, φ.eval W (x :: v) ↔ f x) : ZFSet.sep f X ∈ W := by
  have h := B.sep φ hb v hv X hX
  have eq : ZFSet.sep f X = ZFSet.sep (fun x => φ.eval W (x :: v)) X := by
    apply ZFSet.ext
    intro x
    rw [mem_sep,mem_sep]
    exact and_congr_right fun hx => (e x hx).symm
  rwa [eq]

end BoundedOps

end IU1082.Conventional
