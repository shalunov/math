import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Cardinal
namespace Pins
universe u v

theorem small_union {P : Type u} {ι : Type v} {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (f : ι → Set P) (hi : Cardinal.lift.{u} (#ι) ≤ Cardinal.lift.{v} κ)
    (hf : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ := by
  rw [← Cardinal.lift_le.{v}]
  refine (mk_iUnion_le_lift _).trans ((mul_le_mul' hi (ciSup_le' ?_)).trans_eq
    (mul_eq_self (aleph0_le_lift.mpr hk)))
  exact fun i => Cardinal.lift_le.mpr (hf i)

/-- A nonempty forcing fragment of size at most κ closed under all prescribed
    binary witness sets of size at most κ. -/
theorem close_small {P : Type u} [Nonempty P] (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ)
    (f : P → P → Set P) (hf : ∀ i j, #(f i j) ≤ κ) :
    ∃ M : Set P, M.Nonempty ∧ #M ≤ κ ∧ ∀ i ∈ M, ∀ j ∈ M, f i j ⊆ M := by
  obtain ⟨p⟩ := ‹Nonempty P›
  let inc : Set P → Set P := fun A => A ∪ ⋃ i : A, ⋃ j : A, f i j
  have bound (A : Set P) (h : #A ≤ κ) : #(inc A) ≤ κ := by
    have base : Cardinal.lift.{u} #A ≤ Cardinal.lift.{u} κ := Cardinal.lift_le.mpr h
    have inner (i : A) : #(⋃ j : A, f i j) ≤ κ :=
      small_union hk (fun j : A => f i j) base (fun j => hf i j)
    have both : #(⋃ i : A, ⋃ j : A, f i j) ≤ κ :=
      small_union hk (fun i : A => ⋃ j : A, f i j) base inner
    exact (mk_union_le _ _).trans ((add_le_add h both).trans_eq (add_eq_self hk))
  let S : ℕ → Set P := Nat.rec {p} (fun _ A => inc A)
  have step (n : ℕ) : S n ≤ S (n+1) := subset_union_left
  have mono : Monotone S := monotone_nat_of_le_succ step
  have size (n : ℕ) : #↥(S n) ≤ κ := by
    induction n with
    | zero =>
      change #({p} : Set P) ≤ κ
      rw [mk_singleton]
      exact one_le_aleph0.trans hk
    | succ n ih => exact bound (S n) ih
  refine ⟨⋃ n, S n, ⟨p,mem_iUnion.mpr ⟨0,mem_singleton _⟩⟩,
    small_union hk S (by simpa using hk) size, ?_⟩
  intro i hi j hj
  obtain ⟨m,hm⟩ := mem_iUnion.mp hi
  obtain ⟨n,hn⟩ := mem_iUnion.mp hj
  let k := max m n
  let a : S k := ⟨i,mono (le_max_left m n) hm⟩
  let b : S k := ⟨j,mono (le_max_right m n) hn⟩
  intro x hx
  refine mem_iUnion.mpr ⟨k+1,?_⟩
  change x ∈ inc (S k)
  exact Or.inr (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,hx⟩⟩)

end Pins
#print axioms Pins.small_union
#print axioms Pins.close_small
