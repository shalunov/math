import IU892DBranch

/-! In one game a compatible prefix fixes the last word before the opponent's next turn. The failure to realize any extension is tested against all internal scripts agreeing with this prefix. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def AnchorBelow (U f i X : M) : Prop := ∃ a, HasBoth U i f a ∧ Sub a X

theorem D.AnchorBelow (U f i X : α) :
    D fun v : α → M => AnchorBelow (v U) (v f) (v i) (v X) := by
  unfold IU.SmallTests.AnchorBelow
  apply D.ex
  apply D.conj
  apply D.HasBoth
  apply D.sub

def Routed (U f i X : M) : Prop := AnchorBelow U f i X ∧ ∀ j, j ∈ₘ i → AnchorBelow U f j X

theorem D.Routed (U f i X : α) :
    D fun v : α → M => Routed (v U) (v f) (v i) (v X) := by
  unfold IU.SmallTests.Routed
  apply D.conj
  apply D.AnchorBelow
  apply D.all
  apply D.imp
  apply D.atom
  apply D.AnchorBelow

def MissedReply (U h X w : M) : Prop := ∃ i f a, Stem h i w ∧ MapTo f w w ∧ Sub h f ∧
    HasBoth U i f a ∧ Sub a X ∧
    ¬ ∃ j g b, Succ j i ∧ MapTo g w w ∧ Sub h g ∧ HasBoth U j g b ∧ Sub b X

theorem D.MissedReply (U h X w : α) :
    D fun v : α → M => MissedReply (v U) (v h) (v X) (v w) := by
  unfold IU.SmallTests.MissedReply
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Stem
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.sub
  apply D.conj
  apply D.HasBoth
  apply D.conj
  apply D.sub
  apply D.neg
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.sub
  apply D.conj
  apply D.HasBoth
  apply D.sub

def ErrorSet (e U h c w : M) : Prop := ∀ X, X ∈ₘ e ↔ (X ∈ₘ c ∧ MissedReply U h X w)

theorem D.ErrorSet (e U h c w : α) :
    D fun v : α → M => ErrorSet (v e) (v U) (v h) (v c) (v w) := by
  unfold IU.SmallTests.ErrorSet
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.MissedReply

end IU.SmallTests
