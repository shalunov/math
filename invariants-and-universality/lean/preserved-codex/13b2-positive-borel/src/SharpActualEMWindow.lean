import SharpActualEMObservedSelector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Internal assignment comparison over a common lower segment and a
fixed, ordinal-indexed block of later names, with no standardness bound. -/
def sharpEMWindowChange (V : ZFCModel.{0}) (A b x y d Z U C S : V.obj) : Prop :=
  ∀ a e, V.Map a V.omega U → V.Map e V.omega U →
    (∀ h, V.mem h V.omega →
      (V.app a h = V.app e h ∧ (V.app a h = A ∨ V.mem (V.app a h) b ∨
        ∃ l, V.mem l d ∧ V.app a h = V.app Z l)) ∨
      (V.app a h = x ∧ V.app e h = y)) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c e)

end IU13B2.Dyadic.InternalTree.Loom
