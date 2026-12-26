import IU844Law

/-!
Invariants and Universality §8.4.4, cmp:lem:pospart.
All set variables, including positive level indices, are interpreted in M.
App U r t in a square denotes membership of the ordered pair (r,t) in U.
-/

namespace IU844
universe u
variable {M : Type u} [L.Structure M]

def OpenSquare (w c U : M) : Prop :=
  (∀ p, p ∈ᵐ U → ∃ r t, r ∈ᵐ c ∧ t ∈ᵐ c ∧ Ordered r t p) ∧
  ∀ r t, r ∈ᵐ c → t ∈ᵐ c → App U r t → ∃ i j, i ∈ᵐ w ∧ j ∈ᵐ w ∧
    ∀ s u, s ∈ᵐ c → u ∈ᵐ c → PrefixEq r s i → PrefixEq t u j → App U s u

def Horizontal (c U t H : M) : Prop := ∀ r, r ∈ᵐ H ↔ r ∈ᵐ c ∧ App U r t

def Level (w c coin n U : M) : Prop :=
  OpenSquare w c U ∧
  ∀ t, t ∈ᵐ c → ∃ H a d, Horizontal c U t H ∧ App coin H a ∧ Dyadic w n d ∧ Sub a d

def PositiveIndices (w I : M) : Prop :=
  ∀ i, i ∈ᵐ I ↔ i ∈ᵐ w ∧ InhabitedSet i

def Test (w c coin T : M) : Prop :=
  ∃ I, PositiveIndices w I ∧ Graph T I ∧
    ∀ n U, n ∈ᵐ I → App T n U → Level w c coin n U

def SectionSet (c T r A : M) : Prop :=
  ∀ t, t ∈ᵐ A ↔ t ∈ᵐ c ∧ ∀ n U, App T n U → App U r t

def RawZero (w c coin q τ : M) : Prop :=
  ∀ T, Test w c coin T → ∃ E, Null coin E ∧
    ∀ r, r ∈ᵐ c → ¬ r ∈ᵐ E → ∃ A, SectionSet c T r A ∧ Small q τ A

/-- The exact quantified compact-avoidance input, independent of any fair law or test. -/
def Clause842 : Prop :=
  ∀ (M : Type u) [L.Structure M], ZF M → ∀ w : M, Omega w → AD w →
    ∀ c : M, Cantor w c → ∀ Y q : M, CountableQuotient w c Y q →
      CompactAvoidance w c Y q

/-- Full mathematical target. Each instance includes the designated fair probability. -/
def Statement : Prop :=
  ∀ (M : Type u) [L.Structure M], ZF M → ∀ w : M, Omega w → AD w →
    ∀ c : M, Cantor w c → ∀ coin : M, Fair w c coin →
      ∀ Y q : M, CountableQuotient w c Y q →
        ∀ τ : M, FullProbability w Y τ → RawZero w c coin q τ →
          HasPart w c Y q τ

/-- Type requested of the consumer while the independent clause is unavailable. -/
def Consumer : Prop := Clause842.{u} → Statement.{u}

end IU844
