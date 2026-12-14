module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import CutBasis

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)


def dim (P : Submodule K V) : ℝ := (finrank K P : ℝ)

lemma dim_mono {P Q : Submodule K V} (h : P ≤ Q) : dim P ≤ dim Q :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

lemma dim_inc (P Q : Submodule K V) : dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq P Q

@[simp] lemma dim_bot : dim (⊥ : Submodule K V) = 0 := by simp [dim]

lemma dim_map (A : V ≃ₗ[K] V) (P : Submodule K V) :
    dim (P.map (A : V →ₗ[K] V)) = dim P := by
  simp [dim,LinearEquiv.finrank_map_eq]

def keeps (A : V →ₗ[K] V) := S ⊓ S.comap A
def loss (A : V →ₗ[K] V) := dim S - dim (keeps S A)

@[simp] lemma mem_keeps {A : V →ₗ[K] V} {x : V} : x ∈ keeps S A ↔ x ∈ S ∧ A x ∈ S := Iff.rfl

lemma loss_nonneg (A : V →ₗ[K] V) : 0 ≤ loss S A :=
  sub_nonneg.mpr (dim_mono (show keeps S A ≤ S from inf_le_left))

lemma loss_bound {A B C : V →ₗ[K] V}
    (h : ∀ x ∈ S, B x ∈ S → C x ∈ S → A x ∈ S) :
    loss S A ≤ loss S B + loss S C := by
  have hs : keeps S B ⊔ keeps S C ≤ S := sup_le inf_le_left inf_le_left
  have hi : keeps S B ⊓ keeps S C ≤ keeps S A := by
    intro x hx
    exact ⟨hx.1.1,h x hx.1.1 hx.1.2 hx.2.2⟩
  unfold loss
  linarith [dim_mono hs, dim_mono hi, dim_inc (keeps S B) (keeps S C)]

lemma loss_symm (A : V ≃ₗ[K] V) :
    loss S (A.symm : V →ₗ[K] V) = loss S (A : V →ₗ[K] V) := by
  have hh : (keeps S A.toLinearMap).map A.toLinearMap = keeps S A.symm.toLinearMap := by
    ext x
    rw [Submodule.mem_map,mem_keeps]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_keeps] at hy
      exact ⟨hy.2,by simpa using hy.1⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨A.symm x,?_,A.apply_symm_apply x⟩
      rw [mem_keeps]; exact ⟨h₂,by simpa using h₁⟩
  unfold loss
  rw [← hh,dim_map]

lemma loss_comp (A B : V ≃ₗ[K] V) :
    loss S (A.trans B).toLinearMap ≤ loss S A.toLinearMap + loss S B.toLinearMap := by
  have hi : ((keeps S A.toLinearMap).map A.toLinearMap ⊓ keeps S B.toLinearMap) ≤
      (keeps S (A.trans B).toLinearMap).map A.toLinearMap := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy.1
    exact ⟨x,⟨hx.1,hy.2.2⟩,rfl⟩
  have hs : (keeps S A.toLinearMap).map A.toLinearMap ⊔ keeps S B.toLinearMap ≤ S :=
    sup_le (Submodule.map_le_iff_le_comap.mpr inf_le_right) inf_le_left
  have eq := dim_inc ((keeps S A.toLinearMap).map A.toLinearMap) (keeps S B.toLinearMap)
  have low := dim_mono hi
  rw [dim_map] at low
  rw [dim_map] at eq
  unfold loss
  linarith [dim_mono hs]

end Spectral
