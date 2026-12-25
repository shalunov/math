module
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Set.Basic

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary

/-- Terms in the language of semigroups with zero. Each equation has finitely
many variables, which may always be renamed into ℕ. -/
inductive Word where
  | zero
  | var (i : ℕ)
  | mul (p q : Word)

def Word.eval {S : Type u} [Mul S] [Zero S] (v : ℕ → S) : Word → S
  | .zero => 0
  | .var i => v i
  | .mul p q => p.eval v * q.eval v

/-- The full equational class determined by an arbitrary set of identities. -/
def Models (E : Set (Word × Word)) (S : Type u) [Mul S] [Zero S] : Prop :=
  ∀ e ∈ E, ∀ v : ℕ → S, e.1.eval v = e.2.eval v

end IU.Root.Ch17.JointGroups.Boundary
