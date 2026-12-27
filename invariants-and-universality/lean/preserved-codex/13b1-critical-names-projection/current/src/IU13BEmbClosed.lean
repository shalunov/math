import IU13BEmbBisim

namespace IU13B1.Large
open IU16410 IU11121.Extension

def CompleteRows {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
    (C : Presentation P) (W T : M.obj) :=
  ∀ p x y, P.valid p → M.mem x W → M.mem y W →
    (M.atPair T p (M.ordered x y) ↔
      Step M C.edges T p x y ∧ Step M C.edges T p y x)

end IU13B1.Large
