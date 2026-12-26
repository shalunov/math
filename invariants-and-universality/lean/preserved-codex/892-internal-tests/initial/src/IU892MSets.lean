import IU892MLogic

/-! Pure membership definitions of the model's natural numbers, finite words, maps and countability. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def EmptySet (a : M) : Prop := ∀ x, ¬ x ∈ₘ a

theorem D.EmptySet (a : α) :
    D fun v : α → M => EmptySet (v a) := by
  unfold IU.SmallTests.EmptySet
  apply D.all
  apply D.neg
  apply D.atom

def Singleton (s a : M) : Prop := ∀ x, x ∈ₘ s ↔ x = a

theorem D.Singleton (s a : α) :
    D fun v : α → M => Singleton (v s) (v a) := by
  unfold IU.SmallTests.Singleton
  apply D.all
  apply D.iff
  apply D.atom
  apply D.eq

def Double (s a b : M) : Prop := ∀ x, x ∈ₘ s ↔ (x = a ∨ x = b)

theorem D.Double (s a b : α) :
    D fun v : α → M => Double (v s) (v a) (v b) := by
  unfold IU.SmallTests.Double
  apply D.all
  apply D.iff
  apply D.atom
  apply D.disj
  apply D.eq
  apply D.eq

def Succ (s a : M) : Prop := ∀ x, x ∈ₘ s ↔ (x ∈ₘ a ∨ x = a)

theorem D.Succ (s a : α) :
    D fun v : α → M => Succ (v s) (v a) := by
  unfold IU.SmallTests.Succ
  apply D.all
  apply D.iff
  apply D.atom
  apply D.disj
  apply D.atom
  apply D.eq

def InductiveSet (a : M) : Prop := (∃ z, EmptySet z ∧ z ∈ₘ a) ∧
    ∀ i s, i ∈ₘ a → Succ s i → s ∈ₘ a

theorem D.InductiveSet (a : α) :
    D fun v : α → M => InductiveSet (v a) := by
  unfold IU.SmallTests.InductiveSet
  apply D.conj
  apply D.ex
  apply D.conj
  apply D.EmptySet
  apply D.atom
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Succ
  apply D.atom

def Omega (w : M) : Prop := InductiveSet w ∧ ∀ a, InductiveSet a → Sub w a

theorem D.Omega (w : α) :
    D fun v : α → M => Omega (v w) := by
  unfold IU.SmallTests.Omega
  apply D.conj
  apply D.InductiveSet
  apply D.all
  apply D.imp
  apply D.InductiveSet
  apply D.sub

def Binary (b : M) : Prop := ∃ z o, EmptySet z ∧ Succ o z ∧ Succ b o

theorem D.Binary (b : α) :
    D fun v : α → M => Binary (v b) := by
  unfold IU.SmallTests.Binary
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.EmptySet
  apply D.conj
  apply D.Succ
  apply D.Succ

def OP (p x y : M) : Prop := ∃ s d, Singleton s x ∧ Double d x y ∧ Double p s d

theorem D.OP (p x y : α) :
    D fun v : α → M => OP (v p) (v x) (v y) := by
  unfold IU.SmallTests.OP
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Singleton
  apply D.conj
  apply D.Double
  apply D.Double

def Get (f x y : M) : Prop := ∃ p, OP p x y ∧ p ∈ₘ f

theorem D.Get (f x y : α) :
    D fun v : α → M => Get (v f) (v x) (v y) := by
  unfold IU.SmallTests.Get
  apply D.ex
  apply D.conj
  apply D.OP
  apply D.atom

def SingleVal (f : M) : Prop := ∀ x y t, Get f x y → Get f x t → y = t

theorem D.SingleVal (f : α) :
    D fun v : α → M => SingleVal (v f) := by
  unfold IU.SmallTests.SingleVal
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.eq

def Graph (f a : M) : Prop := (∀ p, p ∈ₘ f → ∃ x y, x ∈ₘ a ∧ OP p x y) ∧
    (∀ x, x ∈ₘ a → ∃ y, Get f x y) ∧ SingleVal f

theorem D.Graph (f a : α) :
    D fun v : α → M => Graph (v f) (v a) := by
  unfold IU.SmallTests.Graph
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.OP
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.Get
  apply D.SingleVal

def MapTo (f a b : M) : Prop := Graph f a ∧ ∀ x y, Get f x y → y ∈ₘ b

theorem D.MapTo (f a b : α) :
    D fun v : α → M => MapTo (v f) (v a) (v b) := by
  unfold IU.SmallTests.MapTo
  apply D.conj
  apply D.Graph
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.atom

def ProductOf (d a b : M) : Prop := ∀ p, p ∈ₘ d ↔ (∃ x y, x ∈ₘ a ∧ y ∈ₘ b ∧ OP p x y)

theorem D.ProductOf (d a b : α) :
    D fun v : α → M => ProductOf (v d) (v a) (v b) := by
  unfold IU.SmallTests.ProductOf
  apply D.all
  apply D.iff
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.OP

def PowerOf (t n c : M) : Prop := ∀ x, x ∈ₘ t ↔ MapTo x n c

theorem D.PowerOf (t n c : α) :
    D fun v : α → M => PowerOf (v t) (v n) (v c) := by
  unfold IU.SmallTests.PowerOf
  apply D.all
  apply D.iff
  apply D.atom
  apply D.MapTo

def CantorSpace (c w : M) : Prop := ∃ b, Binary b ∧ PowerOf c w b

theorem D.CantorSpace (c w : α) :
    D fun v : α → M => CantorSpace (v c) (v w) := by
  unfold IU.SmallTests.CantorSpace
  apply D.ex
  apply D.conj
  apply D.Binary
  apply D.PowerOf

def InjectiveOn (f : M) : Prop := ∀ x y z, Get f x z → Get f y z → x = y

theorem D.InjectiveOn (f : α) :
    D fun v : α → M => InjectiveOn (v f) := by
  unfold IU.SmallTests.InjectiveOn
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.eq

def CountableIn (a w : M) : Prop := ∃ f, MapTo f a w ∧ InjectiveOn f

theorem D.CountableIn (a w : α) :
    D fun v : α → M => CountableIn (v a) (v w) := by
  unfold IU.SmallTests.CountableIn
  apply D.ex
  apply D.conj
  apply D.MapTo
  apply D.InjectiveOn

def PrefixOf (f x n : M) : Prop := Graph f n ∧ Sub f x

theorem D.PrefixOf (f x n : α) :
    D fun v : α → M => PrefixOf (v f) (v x) (v n) := by
  unfold IU.SmallTests.PrefixOf
  apply D.conj
  apply D.Graph
  apply D.sub

def Word (s w : M) : Prop := ∃ b n, Binary b ∧ n ∈ₘ w ∧ MapTo s n b

theorem D.Word (s w : α) :
    D fun v : α → M => Word (v s) (v w) := by
  unfold IU.SmallTests.Word
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Binary
  apply D.conj
  apply D.atom
  apply D.MapTo

def HasBoth (f x y z : M) : Prop := ∃ p, OP p x y ∧ Get f p z

theorem D.HasBoth (f x y z : α) :
    D fun v : α → M => HasBoth (v f) (v x) (v y) (v z) := by
  unfold IU.SmallTests.HasBoth
  apply D.ex
  apply D.conj
  apply D.OP
  apply D.Get

end IU.SmallTests
