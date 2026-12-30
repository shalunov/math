import SharpActualEMReceiverTails
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- An internally finite increasing tuple of members of J no earlier than i. -/
def sharpEMFrameLater (V : ZFCModel.{0}) (U : V.obj) (J : V.obj → Prop)
    (i n z : V.obj) : Prop :=
  V.Map z n U ∧
  (∀ k, V.mem k n → J (V.app z k) ∧ ¬V.mem (V.app z k) i) ∧
  ∀ k l, V.mem k n → V.mem l n → V.mem k l → V.mem (V.app z k) (V.app z l)

def sharpEMFrameVaries (V : ZFCModel.{0}) (A i n z t x y : V.obj) : Prop :=
  (x = y ∧ (x = A ∨ V.mem x i)) ∨
  ∃ k, V.mem k n ∧ V.app z k = x ∧ V.app t k = y

/-- A test on literal codes and internal assignments. Its length and
slot quantifiers include every natural of the ambient model. -/
def sharpEMFrameGood (V : ZFCModel.{0}) (A U C S : V.obj) (J : V.obj → Prop) : Prop :=
  ∀ i, J i → ∀ n, V.mem n V.omega → ∀ z t,
    sharpEMFrameLater V U J i n z → sharpEMFrameLater V U J i n t →
    ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
      (∀ p, V.mem p V.omega → sharpEMFrameVaries V A i n z t (V.app a p) (V.app b p)) →
      ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)

end IU13B2.Dyadic.InternalTree.Loom
