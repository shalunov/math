import SharpActualEMGrammarHeads
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The three bounded hull operations used in finite syntax padding. -/
structure SharpEMMountClosure (V : ZFCModel.{0}) (H : V.obj) : Prop where
  pair : ∀ x y, V.mem x H → V.mem y H → V.mem (V.pair x y) H
  sUnion : ∀ x, V.mem x H → V.mem (V.sUnion x) H
  tail : ∀ b, V.mem b V.omega → ∃ L, V.mem L H ∧ ∀ z, V.mem z L ↔
    ∃ i, V.mem i V.omega ∧ ¬ V.mem i b ∧ z = V.ordered i V.empty

end IU13B2.Dyadic.InternalTree.Loom
