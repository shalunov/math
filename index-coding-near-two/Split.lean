module

public import Loss

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Spectrum (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  atom : ι → V →ₗ[K] V
  complete : ∀ x, ∑ i, atom i x = x
  extract : ∀ i j x, atom i (atom j x) = if i = j then atom i x else 0

namespace Spectrum
variable (E : Spectrum ι K V)
def proj (A : Finset ι) : V →ₗ[K] V := ∑ i ∈ A, E.atom i

lemma test (i : ι) (A : Finset ι) (x : V) :
    E.atom i (E.proj A x) = if i ∈ A then E.atom i x else 0 := by
  simp [proj,LinearMap.sum_apply,map_sum,extract]

lemma determine {x y : V} (h : ∀ i, E.atom i x = E.atom i y) : x = y := by
  rw [← E.complete x,← E.complete y]
  exact Finset.sum_congr rfl fun i _ => h i

def stay (A : Finset ι) : Submodule K V where
  carrier := {x | x ∈ S ∧ ∀ i ∉ A, E.atom i x = 0}
  zero_mem' := ⟨S.zero_mem,by simp⟩
  add_mem' h g := ⟨S.add_mem h.1 g.1, fun i hi => by rw [map_add,h.2 i hi,g.2 i hi,add_zero]⟩
  smul_mem' a _ h := ⟨S.smul_mem a h.1, fun i hi => by rw [map_smul,h.2 i hi,smul_zero]⟩

lemma stay_le (A : Finset ι) : E.stay S A ≤ S := fun _ h => h.1

lemma stay_mono {A B : Finset ι} (h : A ⊆ B) : E.stay S A ≤ E.stay S B :=
  fun _ hx => ⟨hx.1,fun i hi => hx.2 i (mt (@h i) hi)⟩

lemma stay_inter (A B : Finset ι) :
    E.stay S (A ∩ B) = E.stay S A ⊓ E.stay S B := by
  apply le_antisymm (le_inf (E.stay_mono S (inter_subset_left)) (E.stay_mono S (inter_subset_right)))
  intro x hx
  refine ⟨hx.1.1, ?_⟩
  intro i hi
  by_cases ha : i ∈ A
  · exact hx.2.2 i (fun hb => hi (mem_inter.mpr ⟨ha,hb⟩))
  · exact hx.1.2 i ha

lemma stay_super (A B : Finset ι) :
    dim (E.stay S A) + dim (E.stay S B) ≤ dim (E.stay S (A ∪ B)) + dim (E.stay S (A ∩ B)) := by
  rw [← dim_inc, E.stay_inter]
  apply add_le_add_left
  exact dim_mono (sup_le (E.stay_mono S subset_union_left) (E.stay_mono S subset_union_right))

@[simp] lemma stay_empty : E.stay S ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact (Submodule.mem_bot K).mpr (E.determine fun i => by rw [hx.2 i (notMem_empty i), map_zero])

@[simp] lemma stay_total : E.stay S univ = S := by
  apply le_antisymm (E.stay_le S _)
  exact fun _ hx => ⟨hx,by simp⟩

lemma keeps_proj (A : Finset ι) :
    keeps S (E.proj A) = E.stay S A ⊔ E.stay S Aᶜ := by
  apply le_antisymm
  · intro x hx
    apply Submodule.mem_sup.mpr
    refine ⟨E.proj A x, ⟨hx.2,?_⟩, x - E.proj A x, ⟨S.sub_mem hx.1 hx.2,?_⟩, add_sub_cancel _ _⟩
    · intro i hi; simp [E.test,hi]
    · intro i hi; simp only [mem_compl,not_not] at hi; simp [map_sub,E.test,hi]
  · apply sup_le
    · intro x hx
      have h : E.proj A x = x := by
        apply E.determine
        intro i; rw [E.test]
        split_ifs with h
        · rfl
        · exact (hx.2 i h).symm
      exact ⟨hx.1,show E.proj A x ∈ S from h.symm ▸ hx.1⟩
    · intro x hx
      have h : E.proj A x = 0 := by
        apply E.determine
        intro i; rw [E.test,map_zero]
        split_ifs with h
        · exact hx.2 i (by simpa using h)
        · rfl
      exact ⟨hx.1,show E.proj A x ∈ S by rw [h]; exact S.zero_mem⟩

def cut (A : Finset ι) : ℝ := loss S (E.proj A)

lemma cut_eq (A : Finset ι) :
    E.cut S A = dim S - dim (E.stay S A) - dim (E.stay S Aᶜ) := by
  unfold cut loss
  rw [E.keeps_proj]
  have hh := dim_inc (E.stay S A) (E.stay S Aᶜ)
  rw [← E.stay_inter,show A ∩ Aᶜ = ∅ from inf_compl_eq_bot,E.stay_empty,dim_bot] at hh
  linarith

end Spectrum
end Spectral
