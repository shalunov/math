import SharpActualEMSupportedCuts
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

-- Compatibility declaration copied verbatim from V33 SharpMarkedRowTicket.
def sharpSyntaxFingerprint (V : ZFCModel.{0}) (e i C b D : V.obj) : Prop :=
  V.mem i C ∧ V.mem b V.omega ∧ V.sub C b ∧
  (∀ t u v, V.mem u C →
    (sharpTagAt V e t u v ↔ V.mem (V.ordered t (V.ordered u v)) D)) ∧
  ∀ t u v, V.mem (V.ordered t (V.ordered u v)) D →
    V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b ∧
      (V.mem t (sharpChildrenTags V) → V.mem v C)

end IU13B2.Dyadic.InternalTree.Loom
