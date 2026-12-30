import SharpActualEMSilverBridges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The first n slots may additionally fall in B. -/
def sharpEMCrossRow (V : ZFCModel.{0}) (R B n a b : V.obj) : Prop :=
  ∀ h, V.mem h V.omega → V.atPair R (V.app a h) (V.app b h) ∨
    V.mem h n ∧ V.atPair B (V.app a h) (V.app b h)

def sharpEMCrossAt (V : ZFCModel.{0}) (C U W S T R B n : V.obj) : Prop :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega W → sharpEMCrossRow V R B n a b →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c b)

/-- All literal codes and every internally coded pair of assignments. -/
def sharpEMCross (V : ZFCModel.{0}) (C U W S T R : V.obj) : Prop :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega W →
    (∀ h, V.mem h V.omega → V.atPair R (V.app a h) (V.app b h)) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c b)

end IU13B2.Dyadic.InternalTree.Loom
