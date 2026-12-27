import OrderBase16410

/-! A variant with minimality tested only on constructible subsets.
It suffices for the ordinal isomorphism inside the interpreted class. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Construct

def IWOrder (M : ZFCModel.{0}) (A r : M.obj) : Prop :=
  (∀ x, M.mem x A → ¬ M.atPair r x x) ∧
  (∀ x y z, M.mem x A → M.mem y A → M.mem z A →
    M.atPair r x y → M.atPair r y z → M.atPair r x z) ∧
  (∀ x y, M.mem x A → M.mem y A → x = y ∨ M.atPair r x y ∨ M.atPair r y x) ∧
  (∀ S, InL M S → M.sub S A → (∃ x, M.mem x S) →
    ∃ x, M.mem x S ∧ ∀ y, M.mem y S → ¬ M.atPair r y x)

theorem WOrder.toInner {M : ZFCModel.{0}} {A r : M.obj} (w : WOrder M A r) :
    IWOrder M A r := ⟨w.1,w.2.1,w.2.2.1,fun S _ => w.2.2.2 S⟩

end IU16410.Construct
