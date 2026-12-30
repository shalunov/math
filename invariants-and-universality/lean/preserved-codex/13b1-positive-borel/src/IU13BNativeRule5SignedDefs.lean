import IU13BWStrong
import IU13BNativeRule5HistoryBound

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5

-- IU13BNativeOrdinaryLanguages
def ordinaryFrozenLanguagePair (V : ZFCModel.{0}) (Base i p : V.obj) : Prop :=
  ∃ c name, p = V.ordered c name ∧ ∀ raw x, V.atPair name raw x →
    V.mem x Base ∨ x = i

-- RelayMarkedTypeNative
def typeTruth (V : ZFCModel.{0}) (C S a T : V.obj) : Prop :=
  ∀ c, V.mem c T ↔ V.mem c C ∧ V.mem (V.ordered c a) S

-- IU13BNativeFrozenTags
def FrozenTags (V : ZFCModel.{0}) (A B a b Q : V.obj) : Prop :=
  ∀ p, V.mem p Q ↔ (∃ x, p = V.ordered a x ∧ V.mem x A) ∨
    ∃ x, p = V.ordered b x ∧ V.mem x B

end IU13B1.RankClock.Rule5
