import Mathlib.ModelTheory.Definability

/-! Membership semantics for an arbitrary structure, with no external well-foundedness
or correctness requirement on its natural numbers. The ZF schemes use precisely
first-order definable relations with parameters from the structure. -/

namespace IU844
universe u

def L : FirstOrder.Language.{0,0} :=
  ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

variable {M : Type u} [L.Structure M]

def Mem (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := L) (n := 2) ⟨rfl⟩ ![x,y]

scoped infix:50 " ∈ᵐ " => IU844.Mem

def Sub (a b : M) : Prop := ∀ x, x ∈ᵐ a → x ∈ᵐ b
def EmptySet (a : M) : Prop := ∀ x, ¬ x ∈ᵐ a
def InhabitedSet (a : M) : Prop := ∃ x, x ∈ᵐ a
def Pair (a b p : M) : Prop := ∀ x, x ∈ᵐ p ↔ x = a ∨ x = b
def Succ (a b : M) : Prop := ∀ x, x ∈ᵐ b ↔ x ∈ᵐ a ∨ x = a
def Power (a p : M) : Prop := ∀ x, x ∈ᵐ p ↔ Sub x a
def BigUnion (a b : M) : Prop := ∀ x, x ∈ᵐ b ↔ ∃ y, y ∈ᵐ a ∧ x ∈ᵐ y
def Disj (s t : M) : Prop := ∀ x, x ∈ᵐ s → ¬ x ∈ᵐ t
def Union (a b c : M) : Prop := ∀ x, x ∈ᵐ c ↔ x ∈ᵐ a ∨ x ∈ᵐ b
def Diff (a b c : M) : Prop := ∀ x, x ∈ᵐ c ↔ x ∈ᵐ a ∧ ¬ x ∈ᵐ b

def InductiveSet (a : M) : Prop :=
  (∃ z, EmptySet z ∧ z ∈ᵐ a) ∧ ∀ x, x ∈ᵐ a → ∃ y, Succ x y ∧ y ∈ᵐ a
def Omega (w : M) : Prop := InductiveSet w ∧ ∀ a, InductiveSet a → Sub w a

structure ZF (M : Type u) [L.Structure M] : Prop where
  ext : ∀ a b : M, (∀ x, x ∈ᵐ a ↔ x ∈ᵐ b) → a = b
  empty : ∃ z : M, EmptySet z
  pairing : ∀ a b : M, ∃ p, Pair a b p
  union : ∀ a : M, ∃ b, BigUnion a b
  power : ∀ a : M, ∃ p, Power a p
  infinity : ∃ a : M, InductiveSet a
  foundation : ∀ a : M, InhabitedSet a → ∃ x, x ∈ᵐ a ∧ Disj x a
  separation : ∀ P : Set M, (Set.univ : Set M).Definable₁ L P →
    ∀ a : M, ∃ b, ∀ x, x ∈ᵐ b ↔ x ∈ᵐ a ∧ x ∈ P
  replacement : ∀ R : Set (M × M), (Set.univ : Set M).Definable₂ L R →
    ∀ a : M, (∀ x, x ∈ᵐ a → ∃! y, (x,y) ∈ R) →
      ∃ b, ∀ y, y ∈ᵐ b ↔ ∃ x, x ∈ᵐ a ∧ (x,y) ∈ R

def Ordered (x y p : M) : Prop :=
  ∃ s t, Pair x x s ∧ Pair x y t ∧ Pair s t p

def Product (a b c : M) : Prop :=
  ∀ p, p ∈ᵐ c ↔ ∃ x y, x ∈ᵐ a ∧ y ∈ᵐ b ∧ Ordered x y p

def App (f x y : M) : Prop := ∃ p, p ∈ᵐ f ∧ Ordered x y p
def Graph (f a : M) : Prop :=
  (∀ p, p ∈ᵐ f → ∃ x y, x ∈ᵐ a ∧ Ordered x y p) ∧
  ∀ x, x ∈ᵐ a → ∃! y, App f x y

def Maps (f a b : M) : Prop :=
  Graph f a ∧ ∀ x y, x ∈ᵐ a → App f x y → y ∈ᵐ b

def Onto (f a b : M) : Prop :=
  Maps f a b ∧ ∀ y, y ∈ᵐ b → ∃ x, x ∈ᵐ a ∧ App f x y

def Equip (a b : M) : Prop :=
  ∃ f, Onto f a b ∧ ∀ x y z, App f x z → App f y z → x = y

def Image (f a b : M) : Prop :=
  ∀ y, y ∈ᵐ b ↔ ∃ x, x ∈ᵐ a ∧ App f x y

def Preimage (f a b : M) : Prop :=
  ∀ x, x ∈ᵐ b ↔ ∃ y, y ∈ᵐ a ∧ App f x y

def FuncSpace (a b c : M) : Prop := ∀ f, f ∈ᵐ c ↔ Maps f a b

def CountableQuotient (w c Y q : M) : Prop :=
  Onto q c Y ∧ ∀ y, y ∈ᵐ Y → ∃ e, Maps e w c ∧
    ∀ x, x ∈ᵐ c → (App q x y ↔ ∃ i, i ∈ᵐ w ∧ App e i x)

def PrefixEq (x y n : M) : Prop := ∀ i, i ∈ᵐ n → ∀ z, App x i z ↔ App y i z
def Two (b : M) : Prop := ∃ z o, EmptySet z ∧ Succ z o ∧ Succ o b
def Cantor (w c : M) : Prop := ∃ b, Two b ∧ FuncSpace w b c

def NAdd (a b d : M) : Prop :=
  ∃ s t, Disj s t ∧ Union s t d ∧ Equip a s ∧ Equip b t
def NMul (a b d : M) : Prop := ∃ p, Product a b p ∧ Equip d p
def NExpTwo (n d : M) : Prop := ∃ p, Power n p ∧ Equip d p

def Even (w i : M) : Prop := ∃ j, j ∈ᵐ w ∧ NAdd j j i
def Histories (w h : M) : Prop :=
  ∀ s, s ∈ᵐ h ↔ ∃ n, n ∈ᵐ w ∧ Maps s n w

/-- A total strategy may be assigned arbitrary values on the other player's turns. -/
def Follows (w s p : M) (first : Prop) : Prop :=
  ∀ i, i ∈ᵐ w → (Even w i ↔ first) →
    ∀ h, Maps h i w → PrefixEq h p i → ∀ k, App s h k → App p i k

def Wins (w A s : M) (first : Prop) : Prop :=
  (∃ h, Histories w h ∧ Maps s h w) ∧
  ∀ p, Maps p w w → Follows w s p first → (p ∈ᵐ A ↔ first)

def AD (w : M) : Prop :=
  ∀ A, (∀ p, p ∈ᵐ A → Maps p w w) →
    (∃ s, Wins w A s True) ∨ (∃ s, Wins w A s False)

end IU844
