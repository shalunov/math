import IU892DAvoidIndex

/-! Usable bins and paths through their tree, evaluated on the actual internal graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def InBin (a t x U s : M) : Prop := ∀ y, y ∈ₘ a ↔ y ∈ₘ U ∧ ∃ r, HasBoth t x y r ∧ Sub s r

theorem D.InBin (a t x U s : α) :
    D fun v : α → M => InBin (v a) (v t) (v x) (v U) (v s) := by
  unfold IU.SmallTests.InBin
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.HasBoth
  apply D.sub

def Usable (t x U s c w : M) : Prop := ∃ a, InBin a t x U s ∧ ¬ MeagerIn a c w

theorem D.Usable (t x U s c w : α) :
    D fun v : α → M => Usable (v t) (v x) (v U) (v s) (v c) (v w) := by
  unfold IU.SmallTests.Usable
  apply D.ex
  apply D.conj
  apply D.InBin
  apply D.neg
  apply D.MeagerIn

def BadBin (W t x U c w i y : M) : Prop := ∃ s a, Get W i s ∧ InBin a t x U s ∧ MeagerIn a c w ∧ y ∈ₘ a

theorem D.BadBin (W t x U c w i y : α) :
    D fun v : α → M => BadBin (v W) (v t) (v x) (v U) (v c) (v w) (v i) (v y) := by
  unfold IU.SmallTests.BadBin
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.InBin
  apply D.conj
  apply D.MeagerIn
  apply D.atom

def UsablePath (t x U c w r : M) : Prop := ∀ s, Word s w → Sub s r → Usable t x U s c w

theorem D.UsablePath (t x U c w r : α) :
    D fun v : α → M => UsablePath (v t) (v x) (v U) (v c) (v w) (v r) := by
  unfold IU.SmallTests.UsablePath
  apply D.all
  apply D.imp
  apply D.Word
  apply D.imp
  apply D.sub
  apply D.Usable

def Paths (f m t x U c w : M) : Prop := MapTo f m c ∧ InjectiveOn f ∧ ∀ i r, Get f i r → UsablePath t x U c w r

theorem D.Paths (f m t x U c w : α) :
    D fun v : α → M => Paths (v f) (v m) (v t) (v x) (v U) (v c) (v w) := by
  unfold IU.SmallTests.Paths
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.InjectiveOn
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.UsablePath

end IU.SmallTests
