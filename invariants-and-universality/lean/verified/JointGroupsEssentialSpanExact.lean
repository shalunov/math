module
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Order.Zorn
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem sSupIndep_insert_of_disjoint {L : Type u} [CompleteLattice L] [IsModularLattice L]
    {S : Set L} {C : L} (hS : sSupIndep S) (hC : Disjoint C (sSup S)) (hne : C ∉ S) :
    sSupIndep (insert C S) := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · apply hC.mono_right (sSup_le_sSup ?_)
    intro y hy
    exact (Set.mem_insert_iff.mp hy.1).resolve_left (fun h => hy.2 (Set.mem_singleton_iff.mpr h))
  · have hxc : x ≠ C := fun h => hne (h ▸ hx)
    have hcut : (insert C S) \ {x} = insert C (S \ {x}) := by
      rw [Set.insert_sdiff_of_notMem]
      exact fun h => hxc (Set.mem_singleton_iff.mp h).symm
    rw [hcut,sSup_insert,sup_comm]
    apply (hS hx).disjoint_sup_right_of_disjoint_sup_left
    exact hC.symm.mono_left (sup_le (le_sSup hx) (sSup_le_sSup Set.sdiff_subset))

/-- Essential independent cyclic sum; no structure theorem for arbitrary abelian groups. -/
theorem exists_essential_cyclic_sum (A : Type u) [AddCommGroup A] :
    ∃ S : Set (Submodule ℤ A), sSupIndep S ∧
      (∀ K ∈ S, ∃ x : A, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x) = K) ∧
      ∀ L : Submodule ℤ A, Disjoint L (sSup S) → L = ⊥ := by
  classical
  let T : Set (Set (Submodule ℤ A)) :=
    {S | sSupIndep S ∧ ∀ K ∈ S, K ≠ ⊥ ∧
      ∃ x : A, AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x) = K}
  obtain ⟨S,hS⟩ := zorn_subset T (by
    intro c hc hcd
    refine ⟨⋃₀ c,⟨iSupIndep_sUnion_of_directed hcd.directedOn (fun U hU => (hc hU).1),?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    intro K hK
    obtain ⟨U,hU,hKU⟩ := Set.mem_sUnion.mp hK
    exact (hc hU).2 K hKU)
  refine ⟨S,hS.prop.1,fun K hK => (hS.prop.2 K hK).2,?_⟩
  intro L hL
  by_contra hn
  have hns : ¬ L ≤ ⊥ := fun h => hn (le_bot_iff.mp h)
  obtain ⟨x,hx,hx₀⟩ := Set.not_subset.mp hns
  have hxne : x ≠ 0 := fun h => hx₀ (by simp [h])
  let C := AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)
  have hxC : x ∈ C := AddSubgroup.mem_zmultiples x
  have hCL : C ≤ L := by
    intro y hy
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (show y ∈ AddSubgroup.zmultiples x from hy)
    exact L.smul_mem n hx
  have hCne : C ≠ ⊥ := fun h => hxne (by simpa only [Submodule.mem_bot] using (show x ∈ (⊥ : Submodule ℤ A) from h ▸ hxC))
  have hCdis := hL.mono_left hCL
  have hno : C ∉ S := fun h => hCne (disjoint_self.mp (hCdis.mono_right (le_sSup h)))
  have hnew : insert C S ∈ T := ⟨sSupIndep_insert_of_disjoint hS.prop.1 hCdis hno,by
    intro K hK
    rcases Set.mem_insert_iff.mp hK with rfl | hK
    · exact ⟨hCne,x,rfl⟩
    · exact hS.prop.2 K hK⟩
  exact hno (hS.le_of_ge hnew (Set.subset_insert _ _) (Set.mem_insert _ _))

#print axioms exists_essential_cyclic_sum
end
end IU.Root.Ch17.JointGroups
