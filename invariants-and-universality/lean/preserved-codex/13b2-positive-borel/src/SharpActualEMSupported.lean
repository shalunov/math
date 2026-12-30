import SharpActualEMSilverJoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- All occurrences of the displayed later names stay fixed. The two
assignments and the root still range over the full internal domains. -/
def sharpEMSupportedChange {m : Nat} (V : ZFCModel.{0}) (A b x y : V.obj)
    (z : Fin m → V.obj) (U C S : V.obj) : Prop :=
  ∀ a d, V.Map a V.omega U → V.Map d V.omega U →
    (∀ h, V.mem h V.omega →
      (V.app a h = V.app d h ∧ (V.app a h = A ∨ V.mem (V.app a h) b ∨ ∃ l, V.app a h = z l)) ∨
      (V.app a h = x ∧ V.app d h = y)) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c d)

def sharpEMSupport {m : Nat} (V : ZFCModel.{0}) (J : V.obj → Prop)
    (y j : V.obj) (z : Fin m → V.obj) :=
  (∀ l, J (z l) ∧ V.mem y (z l) ∧ V.mem (z l) j) ∧
  ∀ l k, l < k → V.mem (z l) (z k)

def sharpEMSupportEnv {m : Nat} (V : ZFCModel.{0}) (A b x y : V.obj)
    (z : Fin m → V.obj) (j : V.obj) :=
  push b (push x (push y (push j (push A (fun n => if h : n < m then z ⟨n,h⟩ else A)))))

end IU13B2.Dyadic.InternalTree.Loom
