import IU13BEmbBisim

namespace IU13B1.Large
open IU16410

def Saturated (M : ZFCModel.{0}) (R S B : M.obj) :=
  ∀ p q x y, M.atPair R q p → M.atPair B x p →
    M.atPair S q (M.ordered x y) → M.atPair B y q

def Keys (M : ZFCModel.{0}) (B X : M.obj) :=
  ∀ x p, M.atPair B x p → M.mem x X

end IU13B1.Large
