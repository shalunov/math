import IU892DCapture

/-! A natural move names a finite binary word. The first player extends through bit i at round i, and the second extends that word. An illegal move loses at its first occurrence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def Plays (W f i a : M) : Prop := ∃ n, Get f i n ∧ Get W n a

theorem D.Plays (W f i a : α) :
    D fun v : α → M => Plays (v W) (v f) (v i) (v a) := by
  unfold IU.SmallTests.Plays
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.Get

def Previous (W s y i a : M) : Prop := (EmptySet i ∧ a = s) ∨ ∃ k, Succ i k ∧ Plays W y k a

theorem D.Previous (W s y i a : α) :
    D fun v : α → M => Previous (v W) (v s) (v y) (v i) (v a) := by
  unfold IU.SmallTests.Previous
  apply D.disj
  apply D.conj
  apply D.EmptySet
  apply D.eq
  apply D.ex
  apply D.conj
  apply D.Succ
  apply D.Plays

def LegalI (W s x y i : M) : Prop := ∃ a b, Previous W s y i a ∧ Plays W x i b ∧ Sub a b ∧ ∃ d, Get b i d

theorem D.LegalI (W s x y i : α) :
    D fun v : α → M => LegalI (v W) (v s) (v x) (v y) (v i) := by
  unfold IU.SmallTests.LegalI
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Previous
  apply D.conj
  apply D.Plays
  apply D.conj
  apply D.sub
  apply D.ex
  apply D.Get

def LegalII (W x y i : M) : Prop := ∃ a b, Plays W x i a ∧ Plays W y i b ∧ Sub a b

theorem D.LegalII (W x y i : α) :
    D fun v : α → M => LegalII (v W) (v x) (v y) (v i) := by
  unfold IU.SmallTests.LegalII
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Plays
  apply D.conj
  apply D.Plays
  apply D.sub

def ValidTo (W s x y i : M) : Prop := ∀ k, k ∈ₘ i → (LegalI W s x y k ∧ LegalII W x y k)

theorem D.ValidTo (W s x y i : α) :
    D fun v : α → M => ValidTo (v W) (v s) (v x) (v y) (v i) := by
  unfold IU.SmallTests.ValidTo
  apply D.all
  apply D.imp
  apply D.atom
  apply D.conj
  apply D.LegalI
  apply D.LegalII

def Follows (W x w X : M) : Prop := ∀ k, k ∈ₘ w → ∃ a, Plays W x k a ∧ Sub a X

theorem D.Follows (W x w X : α) :
    D fun v : α → M => Follows (v W) (v x) (v w) (v X) := by
  unfold IU.SmallTests.Follows
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Plays
  apply D.sub

def Payoff (W s x y w c A : M) : Prop := (∀ i, i ∈ₘ w → ValidTo W s x y i → LegalI W s x y i) ∧
    (ValidTo W s x y w → ∀ X, X ∈ₘ c → Follows W x w X → X ∈ₘ A)

theorem D.Payoff (W s x y w c A : α) :
    D fun v : α → M => Payoff (v W) (v s) (v x) (v y) (v w) (v c) (v A) := by
  unfold IU.SmallTests.Payoff
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.ValidTo
  apply D.LegalI
  apply D.imp
  apply D.ValidTo
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Follows
  apply D.atom

def FirstWord (W s F i y a : M) : Prop := ∃ x, Get F y x ∧ ValidTo W s x y i ∧ Plays W x i a

theorem D.FirstWord (W s F i y a : α) :
    D fun v : α → M => FirstWord (v W) (v s) (v F) (v i) (v y) (v a) := by
  unfold IU.SmallTests.FirstWord
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.ValidTo
  apply D.Plays

def SecondWord (W s F i x a : M) : Prop := ∃ y, Get F x y ∧ ValidTo W s x y i ∧ Previous W s y i a

theorem D.SecondWord (W s F i x a : α) :
    D fun v : α → M => SecondWord (v W) (v s) (v F) (v i) (v x) (v a) := by
  unfold IU.SmallTests.SecondWord
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.ValidTo
  apply D.Previous

end IU.SmallTests
