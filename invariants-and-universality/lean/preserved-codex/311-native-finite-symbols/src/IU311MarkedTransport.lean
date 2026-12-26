import IU311CategoryDock

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open IU311FiniteSymbols
open scoped Classical IU311FiniteSymbols Topology

namespace IU311MarkedTransport

theorem swap_preserves_part {ι : Type*} (part : ℕ → ι) {a b : ℕ} (h : part a = part b) :
    ∀ i, part (Equiv.swap a b i) = part i := by
  intro i
  by_cases ha : i=a
  · subst i
    rw [Equiv.swap_apply_left,h]
  · by_cases hb : i=b
    · subst i
      rw [Equiv.swap_apply_right,h]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Arbitrary injective finite address changes inside parts extend to an
actual within-part permutation; older prescribed addresses do not move. -/
theorem extend_part_relocation {ι : Type*} (part : ℕ → ι) (S : Finset ℕ) (f : ℕ → ℕ)
    (inj : Set.InjOn f (S : Set ℕ)) (keep : ∀ i ∈ S, part (f i) = part i) :
    ∃ p : Perm, (∀ i, part (p i) = part i) ∧ ∀ i ∈ S, p i = f i := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _,fun _ => rfl,fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a S hn ih =>
    have sub : S ⊆ insert a S := Finset.subset_insert _ _
    obtain ⟨p,hp,agree⟩ := ih (inj.mono sub) (fun _ hi => keep _ (sub hi))
    let q := Equiv.swap (p a) (f a)
    have hq : ∀ i, part (q i) = part i :=
      swap_preserves_part part ((hp a).trans (keep a (Finset.mem_insert_self a S)).symm)
    refine ⟨p.trans q,fun i => (hq (p i)).trans (hp i),?_⟩
    intro i hi
    change q (p i) = f i
    rcases Finset.mem_insert.mp hi with rfl|hS
    · exact Equiv.swap_apply_left _ _
    · rw [agree _ hS]
      have h₁ : f i ≠ p a := by
        intro e
        exact hn ((p.injective ((agree _ hS).trans e)).symm ▸ hS)
      have h₂ : f i ≠ f a := by
        intro e
        exact hn ((inj (sub hS) (Finset.mem_insert_self a S) e).symm ▸ hS)
      exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

theorem sections_forward {ι : Type*} {part : ℕ → ι} {A : Family}
    (inv : ByParts part A) {S T : Set ℕ} (σ : Perm) (same : ∀ i, part (σ i) = part i)
    (tracked : ∀ i : ℕ, i ∈ S ↔ σ i ∈ T) (x y : ValueList)
    (marks : ∀ i ∈ S, x i = y (σ i)) :
    sectionList (residual ValueList) A S x ⊆ sectionList (residual ValueList) A T y := by
  intro w hw
  change (∀ᵇ z : ValueList, w ∈ A (mix S x z)) at hw
  have ht := (res_act σ).eventually hw
  change ∀ᵇ z : ValueList, w ∈ A (mix T y z)
  filter_upwards [ht] with z hz
  have e : mix S x (act σ z) = act σ (mix T y z) := by
    funext i
    have h := tracked i
    by_cases ih : i ∈ S
    · simp only [mix,act,ite_eq_left ih,ite_eq_left (h.mp ih)]
      exact marks i ih
    · simp only [mix,act,ite_eq_right ih,ite_eq_right (fun hT => ih (h.mpr hT))]
  rw [e,inv σ same] at hz
  exact hz

theorem sections_equal_under_actual_mark_matching {ι : Type*} {part : ℕ → ι} {A : Family}
    (inv : ByParts part A) (F G : Finset ℕ) (f : ℕ → ℕ)
    (inj : Set.InjOn f (F : Set ℕ)) (hits : f '' (F : Set ℕ) = (G : Set ℕ))
    (keep : ∀ i ∈ F, part (f i) = part i) (x y : ValueList)
    (marks : ∀ i ∈ F, x i = y (f i)) :
    sectionList (residual ValueList) A F x = sectionList (residual ValueList) A G y := by
  obtain ⟨σ,parts,agree⟩ := extend_part_relocation part F f inj keep
  have tracked : ∀ i : ℕ, i ∈ (F : Set ℕ) ↔ σ i ∈ (G : Set ℕ) := by
    intro i
    constructor
    · intro hi
      rw [← hits,agree i hi]
      exact mem_image_of_mem f hi
    · intro hi
      rw [← hits] at hi
      obtain ⟨j,hj,eq⟩ := hi
      exact (σ.injective ((agree j hj).trans eq)) ▸ hj
  have hmatch : ∀ i ∈ (F : Set ℕ), x i = y (σ i) := by
    intro i hi
    rw [agree i hi]
    exact marks i hi
  apply le_antisymm
  · exact sections_forward inv σ parts tracked x y hmatch
  · exact sections_forward inv σ.symm (fun i => (by simpa using (parts (σ.symm i)).symm))
      (fun i => (by simpa using (tracked (σ.symm i)).symm)) y x (fun i hi => by
        have pre : σ.symm i ∈ (F : Set ℕ) := (tracked (σ.symm i)).mpr (by simpa using hi)
        simpa using (hmatch _ pre).symm)

end IU311MarkedTransport

#print axioms IU311MarkedTransport.extend_part_relocation
#print axioms IU311MarkedTransport.sections_equal_under_actual_mark_matching
