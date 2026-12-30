import SharpActualEMSilverInterior
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Actual lower levels reaching cofinally into i. The predicate H need
not be internally definable. -/
def sharpEMAccum (V : ZFCModel.{0}) (H : V.obj → Prop) (i : V.obj) : Prop :=
  V.Ordinal i ∧ V.mem V.omega i ∧ ∀ b, V.mem b i → ∃ h, H h ∧ V.mem b h ∧ V.mem h i

def sharpEMAdherent (V : ZFCModel.{0}) (H : V.obj → Prop) (i : V.obj) : Prop :=
  H i ∨ sharpEMAccum V H i

end IU13B2.Dyadic.InternalTree.Loom
