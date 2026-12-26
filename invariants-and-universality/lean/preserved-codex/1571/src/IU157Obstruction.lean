module
public import JointGroupsOneIntervalExact
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Data.Fin.VecNotation

/-! The finite interval tests of §15.7. The same syntax and semantics work for theories
with arbitrary formulas. Quantifier-freeness is a separate condition. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

abbrev Class (L : Language.{u,u}) := ∀ M : Type u, L.Structure M → Prop

structure Tests (L : Language.{u,u}) (n : ℕ) where
  phi : Bool → L.Formula (Fin 2 × Fin n)
  psi : L.Formula (Fin 3 × Fin n)

variable {L : Language.{u,u}} {n : ℕ}

namespace Tests
variable (p : Tests L n)

def QF : Prop := (∀ b, (p.phi b).IsQF) ∧ p.psi.IsQF

def pair (M : Type u) [L.Structure M] (b : Bool) (x y : Fin n → M) : Prop :=
  (p.phi b).Realize (fun i => ![x,y] i.1 i.2)

def triple (M : Type u) [L.Structure M] (x y z : Fin n → M) : Prop :=
  p.psi.Realize (fun i => ![x,y,z] i.1 i.2)

/-- Only entries i < j of the square table are used. The lift keeps the two
universes in the original IntervalRealizes equal, even for finite diagrams. -/
def FiniteDiagrams (C : Class L) : Prop :=
  ∀ k : ℕ, ∀ f : ULift.{u} (Fin k) → ULift.{u} (Fin k) → Bool,
    ∃ (M : Type u) (s : L.Structure M), letI := s
      C M s ∧ ∃ a, IntervalRealizes (p.pair M) (p.triple M) f a

def Strong (C : Class L) : Prop :=
  ∀ (M : Type u) [s : L.Structure M], C M s → IntervalExclusion (p.pair M) (p.triple M)

def Weak (C : Class L) : Prop :=
  ∀ (M : Type u) [s : L.Structure M], C M s → ∀ a b c d,
    p.pair M false a b → p.pair M true b c → p.pair M true b d → p.triple M a c d →
    p.pair M false a c → p.pair M false a d → p.pair M false c d → False

theorem Strong.weak {p : Tests L n} {C : Class L} (h : p.Strong C) : p.Weak C :=
  fun M _ hM a b c d e₁ e₂ e₃ e₄ _ _ _ => h M hM a b c d e₁ e₂ e₃ e₄

end Tests

def StrongQF (C : Class L) : Prop :=
  ∃ n, ∃ p : Tests L n, p.QF ∧ p.FiniteDiagrams C ∧ p.Strong C

def WeakQF (C : Class L) : Prop :=
  ∃ n, ∃ p : Tests L n, p.QF ∧ p.FiniteDiagrams C ∧ p.Weak C

def WeakFO (C : Class L) : Prop :=
  ∃ n, ∃ p : Tests L n, p.FiniteDiagrams C ∧ p.Weak C

theorem StrongQF.weak {C : Class L} : StrongQF C → WeakQF C :=
  fun ⟨n,p,q,d,s⟩ => ⟨n,p,q,d,s.weak⟩

end IU.Root.Ch17.JointGroups.Boundary.Olive
