module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! Literal basic finite-system/purity definitions and proofs from
JointGroupsIntegerSystemExact. No solution or extension property is assumed. -/
@[expose] public section
open scoped BigOperators
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def IntegerSystem (m n : ℕ) := Fin m → Fin n → ℤ

def IntegerSystem.Solves (A : Type u) [AddCommGroup A] {m n : ℕ}
    (M : IntegerSystem m n) (c : Fin m → A) (x : Fin n → A) : Prop :=
  ∀ i, (∑ j, M i j • x j) = c i

theorem IntegerSystem.Solves.map {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    {m n : ℕ} {M : IntegerSystem m n} {c : Fin m → A} {x : Fin n → A}
    (h : M.Solves A c x) (f : A →+ B) :
    M.Solves B (f ∘ c) (f ∘ x) := by
  intro i
  simpa only [Function.comp_apply,map_sum,map_zsmul] using congrArg f (h i)

def PureAddEmbedding {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A →+ B) : Prop :=
  Function.Injective e ∧ ∀ m n (M : IntegerSystem m n) (c : Fin m → A),
    (∃ y, M.Solves B (e ∘ c) y) → ∃ x, M.Solves A c x

theorem finite_eventual_bound {ι : Type u} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ N : ℕ, ∀ n ≥ N, P i n) : ∃ N : ℕ, ∀ n ≥ N, ∀ i, P i n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun n hn i => hk i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

end
end IU.Root.Ch17.JointGroups
