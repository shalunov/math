module
public import JointGroupsIntegerSystemExact

@[expose] public section
open scoped BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure PPShape where
  rows : ℕ
  aux : ℕ
  matrix : IntegerSystem rows aux
  head : Fin rows → ℤ

instance : Countable PPShape := by
  let code (S : PPShape) : Σ m : ℕ, Σ n : ℕ, (Fin m → Fin n → ℤ) × (Fin m → ℤ) :=
    ⟨S.rows,S.aux,S.matrix,S.head⟩
  exact Function.Injective.countable (f:=code) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)

def PPShape.Solves (A : Type u) [AddCommGroup A] (S : PPShape)
    (c : Fin S.rows → A) (x : A) (y : Fin S.aux → A) : Prop :=
  ∀ i, (∑ j, S.matrix i j • y j) + S.head i • x = c i

def PPShape.fiber (A : Type u) [AddCommGroup A] (S : PPShape)
    (c : Fin S.rows → A) : Set A := {x | ∃ y, S.Solves A c x y}

theorem PPShape.fiber_subset_of_intersects {A : Type u} [AddCommGroup A] (S : PPShape)
    {c₁ c₂ : Fin S.rows → A} {x : A} (h₁ : x ∈ S.fiber A c₁) (h₂ : x ∈ S.fiber A c₂) :
    S.fiber A c₁ ⊆ S.fiber A c₂ := by
  obtain ⟨y₁,h₁⟩ := h₁
  obtain ⟨y₂,h₂⟩ := h₂
  intro z hz
  obtain ⟨y,h⟩ := hz
  refine ⟨fun j => y j + y₂ j - y₁ j,fun i => ?_⟩
  calc
    (∑ j, S.matrix i j • (y j + y₂ j - y₁ j)) + S.head i • z =
        ((∑ j, S.matrix i j • y j) + S.head i • z) +
        ((∑ j, S.matrix i j • y₂ j) + S.head i • x) -
        ((∑ j, S.matrix i j • y₁ j) + S.head i • x) := by
          simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
          abel
    _ = c₂ i := by rw [h i,h₂ i,h₁ i,add_sub_cancel_left]

def PPInstance (A : Type u) := Σ S : PPShape, Fin S.rows → A

def PPInstance.solutions {A : Type u} [AddCommGroup A] (P : PPInstance A) : Set A :=
  P.1.fiber A P.2

def FinitePrefixSatisfiable {A : Type u} [AddCommGroup A] (F : Set (PPInstance A)) : Prop :=
  ∀ s : Finset (PPInstance A), (↑s : Set (PPInstance A)) ⊆ F →
    ∃ x : A, ∀ P ∈ s, x ∈ P.solutions

theorem PPShape.sequence_eventual {A : Type u} [AddCommGroup A] {S : PPShape}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : S.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk x) (sequenceMk ∘ y)) :
    ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk ((∑ j, S.matrix i j • y j) + S.head i • x) = sequenceMk (c i) := by
    simpa only [map_add,map_sum,map_zsmul,Function.comp_apply] using h i
  obtain ⟨k,hk⟩ := (sequenceMk_eq_iff _ _).mp hi
  exact ⟨k,fun l hl => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hk l hl⟩

theorem PPShape.sequence_of_eventual {A : Type u} [AddCommGroup A] {S : PPShape}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k)) :
    S.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk x) (sequenceMk ∘ y) := by
  intro i
  simp only [Function.comp_apply,← map_zsmul,← map_sum,← map_add]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hN k hk i⟩

#print axioms PPShape.fiber_subset_of_intersects
#print axioms PPShape.sequence_eventual
end
end IU.Root.Ch17.JointGroups
