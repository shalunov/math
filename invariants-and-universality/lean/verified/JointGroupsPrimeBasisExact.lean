module
public import JointGroupsEssentialSpanExact
public import JointGroupsPrimeSocleExact
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev cyclicSubmodule {A : Type u} [AddCommGroup A] (x : A) : Submodule ℤ A :=
  AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)

theorem prime_bounded_high_basis {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hk : ∀ x : A, (p^(n+1) : ℕ) • x = 0) :
    ∃ S : Set (Submodule ℤ A), sSupIndep S ∧
      (∀ C ∈ S, ∃ x : A, addOrderOf x = p^(n+1) ∧ cyclicSubmodule x = C) ∧
      (∀ x : A, (p^n : ℕ) • x ∈ sSup S) := by
  classical
  let Cand : Set (Set (Submodule ℤ A)) :=
    {S | sSupIndep S ∧ ∀ C ∈ S, ∃ x : A, addOrderOf x = p^(n+1) ∧ cyclicSubmodule x = C}
  obtain ⟨S,hS⟩ := zorn_subset Cand (by
    intro chain hC hchain
    refine ⟨⋃₀ chain,⟨iSupIndep_sUnion_of_directed hchain.directedOn (fun s hs => (hC hs).1),?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    intro X hX
    obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hX
    exact (hC hs).2 X hx)
  refine ⟨S,hS.prop.1,hS.prop.2,?_⟩
  intro x
  by_cases hx : (p^n : ℕ) • x = 0
  · rw [hx]; exact (sSup S).zero_mem
  have horder : addOrderOf x = p^(n+1) := by
    obtain ⟨k,hk',h⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x))
    have he : k = n+1 := by
      by_contra hne
      have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne hk' hne)
      exact hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp (h ▸ pow_dvd_pow p hlt))
    rwa [he] at h
  let C := cyclicSubmodule x
  have htop : (p^n : ℕ) • x ∈ C :=
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) _
  by_cases hin : C ∈ S
  · exact (le_sSup hin) htop
  have hnd : ¬Disjoint C (sSup S) := fun hd => hin (hS.le_of_ge
    (show insert C S ∈ Cand from ⟨sSupIndep_insert_of_disjoint hS.prop.1 hd hin,fun K hK =>
      (Set.mem_insert_iff.mp hK).elim (fun h => ⟨x,horder,h.symm⟩) (hS.prop.2 K)⟩)
    (Set.subset_insert _ _) (Set.mem_insert _ _))
  obtain ⟨y,hy,hy₀⟩ := Set.not_subset.mp
    (show ¬ (C ⊓ sSup S : Submodule ℤ A) ≤ ⊥ from fun h => hnd (disjoint_iff_inf_le.mpr h))
  have hne : y ≠ 0 := fun h => hy₀ (by simp [h])
  have hyC : y ∈ AddSubgroup.zmultiples x := hy.1
  have hz : (p^n : ℕ) • x ∈ AddSubgroup.zmultiples y := prime_power_socle hp n horder hyC hne
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact hj ▸ (sSup S).smul_mem j hy.2

#print axioms prime_bounded_high_basis
end
end IU.Root.Ch17.JointGroups
