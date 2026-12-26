import IU892DColorList

/-! The color depth depends only on the reciprocal budget and is minimal in the model's omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def SmallDepth (n a mu j w : M) : Prop := ∀ s v, Word s w → Graph s n → Cylinder v s a → Budget mu v j

theorem D.SmallDepth (n a mu j w : α) :
    D fun v : α → M => SmallDepth (v n) (v a) (v mu) (v j) (v w) := by
  unfold IU.SmallTests.SmallDepth
  apply D.all
  apply D.all
  apply D.imp
  apply D.Word
  apply D.imp
  apply D.Graph
  apply D.imp
  apply D.Cylinder
  apply D.Budget

def FixedPalette (a mu d w b n H j : M) : Prop := Succ j d ∧ Binary b ∧ n ∈ₘ w ∧
  SmallDepth n a mu j w ∧ (∀ m, m ∈ₘ n → ¬ SmallDepth m a mu j w) ∧ PowerOf H n b

theorem D.FixedPalette (a mu d w b n H j : α) :
    D fun v : α → M => FixedPalette (v a) (v mu) (v d) (v w) (v b) (v n) (v H) (v j) := by
  unfold IU.SmallTests.FixedPalette
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.Binary
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.SmallDepth
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.neg
  apply D.SmallDepth
  apply D.PowerOf

def Planned (L a c mu d w k : M) : Prop := ∃ b n H j T, FixedPalette a mu d w b n H j ∧
  PowerOf T k b ∧ ColorList L T H a c mu d j w

theorem D.Planned (L a c mu d w k : α) :
    D fun v : α → M => Planned (v L) (v a) (v c) (v mu) (v d) (v w) (v k) := by
  unfold IU.SmallTests.Planned
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.FixedPalette
  apply D.conj
  apply D.PowerOf
  apply D.ColorList

end IU.SmallTests
