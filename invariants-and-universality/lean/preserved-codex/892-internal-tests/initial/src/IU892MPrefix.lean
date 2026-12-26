import IU892MProbability

/-! A prefix has internal length n. Empty set tags category, and an actual Borel law tags almost everywhere. The acceptance set T holds nodes of the whole finite tree of tuples. Its defining equations read from the last variable back to the first. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def Prefix (P n c w : M) : Prop := n ∈ₘ w ∧ Graph P n ∧
    ∀ i q, Get P i q → (EmptySet q ∨ Probability q c w)

theorem D.Prefix (P n c w : α) :
    D fun v : α → M => Prefix (v P) (v n) (v c) (v w) := by
  unfold IU.SmallTests.Prefix
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.disj
  apply D.EmptySet
  apply D.Probability

def Child (z x i y c : M) : Prop := ∃ j, Succ j i ∧ MapTo z j c ∧ Sub x z ∧ Get z i y

theorem D.Child (z x i y c : α) :
    D fun v : α → M => Child (v z) (v x) (v i) (v y) (v c) := by
  unfold IU.SmallTests.Child
  apply D.ex
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.sub
  apply D.Get

def Miss (b T x i c : M) : Prop := ∀ y, y ∈ₘ b ↔
    (y ∈ₘ c ∧ ¬ ∃ z, Child z x i y c ∧ z ∈ₘ T)

theorem D.Miss (b T x i c : α) :
    D fun v : α → M => Miss (v b) (v T) (v x) (v i) (v c) := by
  unfold IU.SmallTests.Miss
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.neg
  apply D.ex
  apply D.conj
  apply D.Child
  apply D.atom

def Small (q b c w : M) : Prop := (EmptySet q ∧ MeagerIn b c w) ∨
    ((¬ EmptySet q) ∧ OuterNull q b c w)

theorem D.Small (q b c w : α) :
    D fun v : α → M => Small (v q) (v b) (v c) (v w) := by
  unfold IU.SmallTests.Small
  apply D.disj
  apply D.conj
  apply D.EmptySet
  apply D.MeagerIn
  apply D.conj
  apply D.neg
  apply D.EmptySet
  apply D.OuterNull

def Step (P T x i c w : M) : Prop := ∃ q b, Get P i q ∧ Miss b T x i c ∧ Small q b c w

theorem D.Step (P T x i c w : α) :
    D fun v : α → M => Step (v P) (v T) (v x) (v i) (v c) (v w) := by
  unfold IU.SmallTests.Step
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.Miss
  apply D.Small

def Tower (P T n c w : M) : Prop := ∀ i x, i ∈ₘ n → MapTo x i c →
    (x ∈ₘ T ↔ Step P T x i c w)

theorem D.Tower (P T n c w : α) :
    D fun v : α → M => Tower (v P) (v T) (v n) (v c) (v w) := by
  unfold IU.SmallTests.Tower
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.Step

def Large (P n a c w : M) : Prop := ∃ T, Tower P T n c w ∧ (∃ z, EmptySet z ∧ z ∈ₘ T) ∧
    ∀ x, MapTo x n c → (x ∈ₘ T ↔ x ∈ₘ a)

theorem D.Large (P n a c w : α) :
    D fun v : α → M => Large (v P) (v n) (v a) (v c) (v w) := by
  unfold IU.SmallTests.Large
  apply D.ex
  apply D.conj
  apply D.Tower
  apply D.conj
  apply D.ex
  apply D.conj
  apply D.EmptySet
  apply D.atom
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.atom

def Fiber (t x r b c : M) : Prop := ∀ y, y ∈ₘ b ↔ (y ∈ₘ c ∧ HasBoth t x y r)

theorem D.Fiber (t x r b c : α) :
    D fun v : α → M => Fiber (v t) (v x) (v r) (v b) (v c) := by
  unfold IU.SmallTests.Fiber
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.HasBoth

def Thin (t x c w : M) : Prop := ∀ r, r ∈ₘ c → ∃ b, Fiber t x r b c ∧ MeagerIn b c w

theorem D.Thin (t x c w : α) :
    D fun v : α → M => Thin (v t) (v x) (v c) (v w) := by
  unfold IU.SmallTests.Thin
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Fiber
  apply D.MeagerIn

def ManyThin (P n t c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ Thin t x c w)

theorem D.ManyThin (P n t c w : α) :
    D fun v : α → M => ManyThin (v P) (v n) (v t) (v c) (v w) := by
  unfold IU.SmallTests.ManyThin
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.Thin

def Avoids (P n u c w : M) : Prop := ∀ d, Sub d c → CountableIn d w →
    ∃ a, Large P n a c w ∧
      ∀ x, MapTo x n c → (x ∈ₘ a ↔ ∃ r, Get u x r ∧ ¬ r ∈ₘ d)

theorem D.Avoids (P n u c w : α) :
    D fun v : α → M => Avoids (v P) (v n) (v u) (v c) (v w) := by
  unfold IU.SmallTests.Avoids
  apply D.all
  apply D.imp
  apply D.sub
  apply D.imp
  apply D.CountableIn
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.neg
  apply D.atom

def FirstGood (t x N c w : M) : Prop := ∃ b, MeagerIn b c w ∧
    ∀ y r, y ∈ₘ c → HasBoth t x y r → (¬ y ∈ₘ b) → r ∈ₘ N

theorem D.FirstGood (t x N c w : α) :
    D fun v : α → M => FirstGood (v t) (v x) (v N) (v c) (v w) := by
  unfold IU.SmallTests.FirstGood
  apply D.ex
  apply D.conj
  apply D.MeagerIn
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.HasBoth
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.atom

def SecondGood (t u x N c w : M) : Prop := ∃ b, MeagerIn b c w ∧
    ∀ y r v, y ∈ₘ c → HasBoth t x y r → Get u x v → (¬ y ∈ₘ b) → Get N r v

theorem D.SecondGood (t u x N c w : α) :
    D fun v : α → M => SecondGood (v t) (v u) (v x) (v N) (v c) (v w) := by
  unfold IU.SmallTests.SecondGood
  apply D.ex
  apply D.conj
  apply D.MeagerIn
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.HasBoth
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.Get

def CoversFirst (P n t N c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ FirstGood t x N c w)

theorem D.CoversFirst (P n t N c w : α) :
    D fun v : α → M => CoversFirst (v P) (v n) (v t) (v N) (v c) (v w) := by
  unfold IU.SmallTests.CoversFirst
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.FirstGood

def CoversSecond (P n t u N c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ SecondGood t u x N c w)

theorem D.CoversSecond (P n t u N c w : α) :
    D fun v : α → M => CoversSecond (v P) (v n) (v t) (v u) (v N) (v c) (v w) := by
  unfold IU.SmallTests.CoversSecond
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.SecondGood

end IU.SmallTests
