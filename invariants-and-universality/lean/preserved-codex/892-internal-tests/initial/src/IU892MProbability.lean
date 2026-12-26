import IU892MTopology

/-! Borel probability via lower cuts of nonnegative rational numbers. Denominators, comparisons, sums, increasing unions and covers are all internal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def Positive (d : M) : Prop := ∃ i, i ∈ₘ d

theorem D.Positive (d : α) :
    D fun v : α → M => Positive (v d) := by
  unfold IU.SmallTests.Positive
  apply D.ex
  apply D.atom

def One (o : M) : Prop := ∃ z, EmptySet z ∧ Succ o z

theorem D.One (o : α) :
    D fun v : α → M => One (v o) := by
  unfold IU.SmallTests.One
  apply D.ex
  apply D.conj
  apply D.EmptySet
  apply D.Succ

def RatCode (n d w : M) : Prop := n ∈ₘ w ∧ d ∈ₘ w ∧ Positive d

theorem D.RatCode (n d w : α) :
    D fun v : α → M => RatCode (v n) (v d) (v w) := by
  unfold IU.SmallTests.RatCode
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.Positive

def Smaller (a b : M) : Prop := ∃ f, MapTo f a b ∧ InjectiveOn f ∧
    ∃ y, y ∈ₘ b ∧ ∀ x, ¬ Get f x y

theorem D.Smaller (a b : α) :
    D fun v : α → M => Smaller (v a) (v b) := by
  unfold IU.SmallTests.Smaller
  apply D.ex
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.InjectiveOn
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.all
  apply D.neg
  apply D.Get

def RatLess (i j k l : M) : Prop := ∃ a b, ProductOf a i l ∧ ProductOf b k j ∧ Smaller a b

theorem D.RatLess (i j k l : α) :
    D fun v : α → M => RatLess (v i) (v j) (v k) (v l) := by
  unfold IU.SmallTests.RatLess
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.ProductOf
  apply D.conj
  apply D.ProductOf
  apply D.Smaller

def SumNat (h i j : M) : Prop := ∃ z o t a b s f,
    EmptySet z ∧ Succ o z ∧ Singleton t o ∧ ProductOf a o i ∧ ProductOf b t j ∧
    JoinSet s a b ∧ MapTo f h s ∧ InjectiveOn f ∧ ∀ y, y ∈ₘ s → ∃ x, Get f x y

theorem D.SumNat (h i j : α) :
    D fun v : α → M => SumNat (v h) (v i) (v j) := by
  unfold IU.SmallTests.SumNat
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.EmptySet
  apply D.conj
  apply D.Succ
  apply D.conj
  apply D.Singleton
  apply D.conj
  apply D.ProductOf
  apply D.conj
  apply D.ProductOf
  apply D.conj
  apply D.JoinSet
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.InjectiveOn
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.Get

def UnitCut (r w : M) : Prop := (∀ p, p ∈ₘ r → ∃ i j, RatCode i j w ∧ i ∈ₘ j ∧ OP p i j) ∧
    (∀ i j k l, RatCode i j w → Get r k l → RatLess i j k l → Get r i j) ∧
    (∀ i j, Get r i j → ∃ k l, Get r k l ∧ RatLess i j k l)

theorem D.UnitCut (r w : α) :
    D fun v : α → M => UnitCut (v r) (v w) := by
  unfold IU.SmallTests.UnitCut
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.RatCode
  apply D.conj
  apply D.atom
  apply D.OP
  apply D.conj
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.RatCode
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.RatLess
  apply D.Get
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.RatLess

def BelowSum (i j a b w : M) : Prop := ∃ d m n h, RatCode m d w ∧ n ∈ₘ w ∧ h ∈ₘ w ∧
    (EmptySet m ∨ Get a m d) ∧ (EmptySet n ∨ Get b n d) ∧
    SumNat h m n ∧ RatLess i j h d

theorem D.BelowSum (i j a b w : α) :
    D fun v : α → M => BelowSum (v i) (v j) (v a) (v b) (v w) := by
  unfold IU.SmallTests.BelowSum
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.RatCode
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.disj
  apply D.EmptySet
  apply D.Get
  apply D.conj
  apply D.disj
  apply D.EmptySet
  apply D.Get
  apply D.conj
  apply D.SumNat
  apply D.RatLess

def AddCuts (r a b w : M) : Prop := ∀ i j, RatCode i j w → (Get r i j ↔ BelowSum i j a b w)

theorem D.AddCuts (r a b w : α) :
    D fun v : α → M => AddCuts (v r) (v a) (v b) (v w) := by
  unfold IU.SmallTests.AddCuts
  apply D.all
  apply D.all
  apply D.imp
  apply D.RatCode
  apply D.iff
  apply D.Get
  apply D.BelowSum

def Increasing (f : M) : Prop := ∀ i j a b, i ∈ₘ j → Get f i a → Get f j b → Sub a b

theorem D.Increasing (f : α) :
    D fun v : α → M => Increasing (v f) := by
  unfold IU.SmallTests.Increasing
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.sub

def PositiveAt (mu a i j : M) : Prop := ∃ r, Get mu a r ∧ Get r i j

theorem D.PositiveAt (mu a i j : α) :
    D fun v : α → M => PositiveAt (v mu) (v a) (v i) (v j) := by
  unfold IU.SmallTests.PositiveAt
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.Get

def ProbabilityOn (mu s c w : M) : Prop := Graph mu s ∧
    (∀ a r, Get mu a r → UnitCut r w) ∧
    (∀ e r, EmptySet e → Get mu e r → EmptySet r) ∧
    (∀ i j, RatCode i j w → i ∈ₘ j → PositiveAt mu c i j) ∧
    (∀ a b t r m n, Get mu a m → Get mu b n → DisjointIn a b → JoinSet t a b →
      Get mu t r → AddCuts r m n w) ∧
    (∀ f t i j, MapTo f w s → Increasing f → SeqUnion t f w → RatCode i j w →
      (PositiveAt mu t i j ↔ ∃ k a, Get f k a ∧ PositiveAt mu a i j))

theorem D.ProbabilityOn (mu s c w : α) :
    D fun v : α → M => ProbabilityOn (v mu) (v s) (v c) (v w) := by
  unfold IU.SmallTests.ProbabilityOn
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.UnitCut
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.EmptySet
  apply D.imp
  apply D.Get
  apply D.EmptySet
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.RatCode
  apply D.imp
  apply D.atom
  apply D.PositiveAt
  apply D.conj
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.DisjointIn
  apply D.imp
  apply D.JoinSet
  apply D.imp
  apply D.Get
  apply D.AddCuts
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.imp
  apply D.Increasing
  apply D.imp
  apply D.SeqUnion
  apply D.imp
  apply D.RatCode
  apply D.iff
  apply D.PositiveAt
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.PositiveAt

def Probability (mu c w : M) : Prop := ∃ s, Borels s c w ∧ ProbabilityOn mu s c w

theorem D.Probability (mu c w : α) :
    D fun v : α → M => Probability (v mu) (v c) (v w) := by
  unfold IU.SmallTests.Probability
  apply D.ex
  apply D.conj
  apply D.Borels
  apply D.ProbabilityOn

def NullBorel (mu a c w : M) : Prop := BorelSet a c w ∧ ∃ r, Get mu a r ∧ EmptySet r

theorem D.NullBorel (mu a c w : α) :
    D fun v : α → M => NullBorel (v mu) (v a) (v c) (v w) := by
  unfold IU.SmallTests.NullBorel
  apply D.conj
  apply D.BorelSet
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.EmptySet

def OuterNull (mu a c w : M) : Prop := Sub a c ∧ ∀ d, d ∈ₘ w → Positive d →
    ∃ b o, BorelSet b c w ∧ Sub a b ∧ One o ∧ ¬ PositiveAt mu b o d

theorem D.OuterNull (mu a c w : α) :
    D fun v : α → M => OuterNull (v mu) (v a) (v c) (v w) := by
  unfold IU.SmallTests.OuterNull
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.Positive
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.BorelSet
  apply D.conj
  apply D.sub
  apply D.conj
  apply D.One
  apply D.neg
  apply D.PositiveAt

def Completed (mu a c w : M) : Prop := Sub a c ∧ ∃ b e, BorelSet b c w ∧ NullBorel mu e c w ∧
    ∀ x, (¬ x ∈ₘ e) → (x ∈ₘ a ↔ x ∈ₘ b)

theorem D.Completed (mu a c w : α) :
    D fun v : α → M => Completed (v mu) (v a) (v c) (v w) := by
  unfold IU.SmallTests.Completed
  apply D.conj
  apply D.sub
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.BorelSet
  apply D.conj
  apply D.NullBorel
  apply D.all
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.iff
  apply D.atom
  apply D.atom

end IU.SmallTests
