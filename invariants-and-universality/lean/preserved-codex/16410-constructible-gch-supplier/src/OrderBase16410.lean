import InnerAleph16410

/-! Strict well-orders on a model set, with the least-element test ranging
over internal subsets. The relation is only inspected on the given set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Construct

def WOrder (M : ZFCModel.{0}) (A r : M.obj) : Prop :=
  (∀ x, M.mem x A → ¬ M.atPair r x x) ∧
  (∀ x y z, M.mem x A → M.mem y A → M.mem z A →
    M.atPair r x y → M.atPair r y z → M.atPair r x z) ∧
  (∀ x y, M.mem x A → M.mem y A → x = y ∨ M.atPair r x y ∨ M.atPair r y x) ∧
  (∀ S, M.sub S A → (∃ x, M.mem x S) →
    ∃ x, M.mem x S ∧ ∀ y, M.mem y S → ¬ M.atPair r y x)

end IU16410.Construct
