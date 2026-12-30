import IU13BNativeRule5MinusFrozen
import IU13BNativeRule5UniformTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- The actual short-token edge and a relativizer that works on every
pair of assignments agreeing on the free variables of each packet. -/
def SelectedDcpMinus (V : ZFCModel.{0})
    (δ Tokens Codes Raw Names F U Low S T Largest Inside u τ q Lq Bq Lower : V.obj) : Prop :=
  ∃ J, V.Map J Lq Lq ∧
    (∀ p, V.mem p Lq → Minus.Works V V.omega Raw Names U Low S T F p (V.app J p)) ∧
    ∃ Short D R A P z M, V.Map D Tokens Short ∧ V.Map R Short δ ∧
      V.Map A Short V.omega ∧ V.Map P Short (V.power Codes) ∧
      V.mem z Short ∧ V.atPair D u z ∧ V.atPair R z τ ∧ V.atPair A z q ∧
      V.atPair P z Bq ∧
      (∃ p, V.atPair Largest q p ∧ V.mem p (V.app P z)) ∧
      (∃ p, V.atPair Inside q p ∧ V.mem p (V.app P z)) ∧
      MinusCut V Lq J (V.app P z) M ∧ M = Lower

theorem full_registered {Free q L Lq S h R : V.obj}
    (clip : ∀ p, V.mem p Lq ↔ V.mem p L ∧ Rule5FreeInPrefix V Free p q)
    (read : Rule5RegisteredTest V Free q Lq S h R) :
    Rule5RegisteredTest V Free q L S h R := by
  obtain ⟨p,r,l,f,s⟩ := read
  exact ⟨p,r,((clip _).mp l).1,f,s⟩

theorem nonempty_pair (V : ZFCModel.{0}) (i a : V.obj) : V.ordered i a ≠ V.empty := by
  intro eq
  have h : V.mem (V.pair i i) (V.ordered i a) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact V.laws.empty_spec _ (eq ▸ h)

end IU13B1.RankClock.Rule5.Scope
