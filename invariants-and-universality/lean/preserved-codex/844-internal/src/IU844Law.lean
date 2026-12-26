import IU844Language

/-! All cuts, algebras, sequences and laws are elements of the very same structure.
A cut for a nonnegative real consists of *all* nonnegative rational names strictly
below it. Thus the bottom cut is empty. Denominators range over the positive
naturals of the structure. -/

namespace IU844
universe u
variable {M : Type u} [L.Structure M]

def Fraction (w a b r : M) : Prop :=
  a ∈ᵐ w ∧ b ∈ᵐ w ∧ InhabitedSet b ∧ Ordered a b r

def Rational (w r : M) : Prop := ∃ a b, Fraction w a b r

def FLt (w r s : M) : Prop :=
  ∃ a b c d u v, Fraction w a b r ∧ Fraction w c d s ∧
    u ∈ᵐ w ∧ v ∈ᵐ w ∧ NMul a d u ∧ NMul c b v ∧ u ∈ᵐ v

def FSum (w r s t : M) : Prop :=
  ∃ a b c d u v e f, Fraction w a b r ∧ Fraction w c d s ∧
    u ∈ᵐ w ∧ v ∈ᵐ w ∧ NMul a d u ∧ NMul c b v ∧
    NAdd u v e ∧ NMul b d f ∧ Fraction w e f t

def FiniteReal (w x : M) : Prop :=
  (∀ r, r ∈ᵐ x → Rational w r) ∧
  (∃ r, Rational w r ∧ ¬ r ∈ᵐ x) ∧
  ∀ r, r ∈ᵐ x ↔ ∃ s, s ∈ᵐ x ∧ FLt w r s

def Positive (w x : M) : Prop := FiniteReal w x ∧ InhabitedSet x
def RLt (x y : M) : Prop := Sub x y ∧ ¬ Sub y x
def RSum (w x y z : M) : Prop :=
  ∀ r, r ∈ᵐ z ↔ r ∈ᵐ x ∨ r ∈ᵐ y ∨
    ∃ a b t, a ∈ᵐ x ∧ b ∈ᵐ y ∧ FSum w a b t ∧ FLt w r t

def UnitMass (w x : M) : Prop :=
  ∀ r, r ∈ᵐ x ↔ ∃ a b, Fraction w a b r ∧ a ∈ᵐ b

def Dyadic (w n x : M) : Prop :=
  ∃ d, d ∈ᵐ w ∧ NExpTwo n d ∧
    ∀ r, r ∈ᵐ x ↔ ∃ a b u, Fraction w a b r ∧ u ∈ᵐ w ∧ NMul a d u ∧ u ∈ᵐ b

def SeqUnion (w f U : M) : Prop :=
  ∀ x, x ∈ᵐ U ↔ ∃ i a, i ∈ᵐ w ∧ App f i a ∧ x ∈ᵐ a

def Increasing (w f : M) : Prop :=
  ∀ i j a b, i ∈ᵐ j → j ∈ᵐ w → App f i a → App f j b → Sub a b

def SigmaAlgebra (w X D : M) : Prop :=
  X ∈ᵐ D ∧ (∀ a, a ∈ᵐ D → Sub a X) ∧
  (∀ a, a ∈ᵐ D → ∃ b, Diff X a b ∧ b ∈ᵐ D) ∧
  ∀ f, Maps f w D → ∃ U, SeqUnion w f U ∧ U ∈ᵐ D

/-- Finite additivity and continuity from below express countable additivity.
The cut of the supremum is exactly the union of cuts. -/
def FiniteLaw (w X D μ : M) : Prop :=
  SigmaAlgebra w X D ∧ Graph μ D ∧
  (∀ a x, a ∈ᵐ D → App μ a x → FiniteReal w x) ∧
  (∀ a x, EmptySet a → App μ a x → EmptySet x) ∧
  (∀ a b c x y z, a ∈ᵐ D → b ∈ᵐ D → Disj a b → Union a b c →
    App μ a x → App μ b y → App μ c z → RSum w x y z) ∧
  ∀ f U u, Maps f w D → Increasing w f → SeqUnion w f U → App μ U u →
    ∀ r, r ∈ᵐ u ↔ ∃ i a b, i ∈ᵐ w ∧ App f i a ∧ App μ a b ∧ r ∈ᵐ b

def MassOne (w X μ : M) : Prop := ∃ x, App μ X x ∧ UnitMass w x
def Null (μ A : M) : Prop := ∃ x, App μ A x ∧ EmptySet x

def OpenSet (w c U : M) : Prop :=
  Sub U c ∧ ∀ t, t ∈ᵐ U → ∃ n, n ∈ᵐ w ∧
    ∀ u, u ∈ᵐ c → PrefixEq t u n → u ∈ᵐ U

def Borel (w c D : M) : Prop :=
  SigmaAlgebra w c D ∧ (∀ U, OpenSet w c U → U ∈ᵐ D) ∧
  ∀ E, SigmaAlgebra w c E → (∀ U, OpenSet w c U → U ∈ᵐ E) → Sub D E

def Covers (U K : M) : Prop := ∀ x, x ∈ᵐ K → ∃ V, V ∈ᵐ U ∧ x ∈ᵐ V
def Compact (w c K : M) : Prop :=
  Sub K c ∧ ∀ U, (∀ V, V ∈ᵐ U → OpenSet w c V) → Covers U K →
    ∃ F n, Sub F U ∧ n ∈ᵐ w ∧ Equip n F ∧ Covers F K

def BorelLaw (w c ρ : M) : Prop := ∃ D, Borel w c D ∧ FiniteLaw w c D ρ
def BorelProbability (w c ρ : M) : Prop := BorelLaw w c ρ ∧ MassOne w c ρ

def Cylinder (c x n A : M) : Prop := ∀ t, t ∈ᵐ A ↔ t ∈ᵐ c ∧ PrefixEq x t n

def Fair (w c coin : M) : Prop :=
  BorelProbability w c coin ∧ ∀ n x, n ∈ᵐ w → x ∈ᵐ c →
    ∃ A v, Cylinder c x n A ∧ App coin A v ∧ Dyadic w n v

def FullLaw (w Y σ : M) : Prop := ∃ D, Power Y D ∧ FiniteLaw w Y D σ
def FullProbability (w Y τ : M) : Prop := FullLaw w Y τ ∧ MassOne w Y τ

/-- An inner and an outer Borel set with exactly the same value. -/
def CompletedValue (ρ A v : M) : Prop :=
  ∃ B D, Sub B A ∧ Sub A D ∧ App ρ B v ∧ App ρ D v

def RepresentedBy (Y q σ ρ : M) : Prop :=
  ∀ B, Sub B Y → ∃ A v, Preimage q B A ∧ App σ B v ∧ CompletedValue ρ A v

def Represented (w c Y q σ : M) : Prop :=
  FullLaw w Y σ ∧ ∃ ρ, BorelLaw w c ρ ∧ RepresentedBy Y q σ ρ

def Dominated (Y σ τ : M) : Prop :=
  ∀ B a b, Sub B Y → App σ B a → App τ B b → Sub a b

def NonzeroLaw (Y σ : M) : Prop := ∃ a, App σ Y a ∧ InhabitedSet a

def HasPart (w c Y q τ : M) : Prop :=
  ∃ σ, Represented w c Y q σ ∧ NonzeroLaw Y σ ∧ Dominated Y σ τ

def Small (q τ A : M) : Prop := ∃ B, Image q A B ∧ Null τ B

def AboveThreshold (w ρ K ε : M) : Prop :=
  ∃ a b o, App ρ K a ∧ RSum w a ε b ∧ UnitMass w o ∧ RLt o b

/-- Clause two only, at the same internal objects as the receiving statement. -/
def CompactAvoidance (w c Y q : M) : Prop :=
  ∀ τ, FullProbability w Y τ → ¬ HasPart w c Y q τ →
    ∀ ρ, BorelProbability w c ρ → ∀ ε, Positive w ε →
      ∃ K, Compact w c K ∧ AboveThreshold w ρ K ε ∧ Small q τ K

end IU844
