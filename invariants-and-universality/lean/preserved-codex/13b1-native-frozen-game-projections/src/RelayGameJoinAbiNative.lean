import RelayGamePlay
import RelayCollapseGameJoinNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2

namespace IU13B2.Dyadic.InternalTree.Loom

theorem leadPlay.native_iff {V : ZFCModel.{0}} {s : V.obj} :
    leadPlay V s ↔ LeadCausal V s := Iff.rfl

theorem replyPlay.native_iff {V : ZFCModel.{0}} {s : V.obj} :
    replyPlay V s ↔ ReplyCausal V s := Iff.rfl

theorem won.native_iff {V : ZFCModel.{0}} {R : V.obj} :
    won V R ↔ leadWinsOn V (V.atPair R) ∨
      replyWinsOn V (fun x y => ¬V.atPair R x y) := Iff.rfl

/-- Same payoff object and same in-model strategies as the checked Wadge receiver.
The collapse inputs are intentionally proof obligations, not new axioms. -/
theorem won_of_complementing_collapse {V E : ZFCModel.{0}}
    {R : V.obj} {T U : E.obj → E.obj → Prop}
    (covers : ∀ x y, E.mem x (E.power E.omega) →
      E.mem y (E.power E.omega) → T x y ∨ U x y)
    (left : leadWinsOn V (V.atPair R) ∨ replyWinsOn E (fun x y => ¬T x y))
    (right : replyWinsOn V (fun x y => ¬V.atPair R x y) ∨ leadWinsOn E (fun x y => ¬U x y)) :
    won V R :=
  won.native_iff.mpr (decision_from_complementing_collapse covers left right)

end IU13B2.Dyadic.InternalTree.Loom
