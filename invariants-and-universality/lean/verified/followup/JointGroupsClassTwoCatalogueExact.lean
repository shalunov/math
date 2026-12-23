module
public import JointGroupsNilpotentFiniteGenerationExact
public import Mathlib.Logic.Equiv.List

@[expose] public section
open scoped Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def tripleCommutatorSet (G : Type u) [Group G] : Set G :=
  Set.range (fun v : G × G × G => ⁅v.1,⁅v.2.1,v.2.2⁆⁆)

instance countable_freeGroup_for_catalogue (α : Type u) [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot (@FreeGroup.Red.Step α)))

abbrev FreeClassTwo (n : ℕ) :=
  FreeGroup (Fin n) ⧸ Subgroup.normalClosure (tripleCommutatorSet (FreeGroup (Fin n)))

instance countable_freeClassTwo (n : ℕ) : Countable (FreeClassTwo n) :=
  (QuotientGroup.mk'_surjective (Subgroup.normalClosure
    (tripleCommutatorSet (FreeGroup (Fin n))))).countable

theorem freeClassTwo_law (n : ℕ) : ClassTwo (FreeClassTwo n) := by
  let K := Subgroup.normalClosure (tripleCommutatorSet (FreeGroup (Fin n)))
  intro x y z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective K y
  obtain ⟨c,rfl⟩ := QuotientGroup.mk'_surjective K z
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(a,b,c),rfl⟩)

theorem countable_subgroups_of_classTwo {G : Type u} [Group G] [Countable G] [Group.FG G]
    (hg : ClassTwo G) : Countable (Subgroup G) := by
  have hex (S : Subgroup G) : ∃ F : Finset G, Subgroup.closure (F : Set G) = S :=
    Subgroup.isMulFG_iff.mp (every_subgroup_fg_of_classTwo hg S)
  choose F hF using hex
  have hinj : Function.Injective F := fun S T h =>
    (hF S).symm.trans ((congrArg (fun A : Finset G => Subgroup.closure (A : Set G)) h).trans (hF T))
  exact hinj.countable

def ClassTwoCatalogue := Σ n : ℕ, {N : Subgroup (FreeClassTwo n) // N.Normal}

instance : Countable ClassTwoCatalogue := by
  let I (n : ℕ) := {N : Subgroup (FreeClassTwo n) // N.Normal}
  let inst (n : ℕ) : Countable (Subgroup (FreeClassTwo n)) :=
    countable_subgroups_of_classTwo (freeClassTwo_law n)
  change Countable (Σ n, I n)
  infer_instance

abbrev ClassTwoCatalogue.GroupAt (i : ClassTwoCatalogue) :=
  letI := i.2.property
  FreeClassTwo i.1 ⧸ i.2.val

instance (i : ClassTwoCatalogue) : Group i.GroupAt := by
  letI := i.2.property
  unfold ClassTwoCatalogue.GroupAt
  infer_instance

instance (i : ClassTwoCatalogue) : Countable i.GroupAt := by
  let := i.2.property
  exact (QuotientGroup.mk'_surjective i.2.val).countable

instance (i : ClassTwoCatalogue) : Group.FG i.GroupAt := by
  let := i.2.property
  unfold ClassTwoCatalogue.GroupAt
  infer_instance

theorem classTwo_catalogue_exhausts {G : Type u} [Group G] [Group.FG G] (hg : ClassTwo G) :
    ∃ i : ClassTwoCatalogue, Nonempty (i.GroupAt ≃* G) := by
  obtain ⟨α,_,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (show Group.FG G from inferInstance)
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let f' := f.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom
  let K := Subgroup.normalClosure (tripleCommutatorSet (FreeGroup (Fin n)))
  have hK : K ≤ f'.ker := Subgroup.normalClosure_le_normal (by
    rintro _ ⟨⟨a,b,c⟩,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hg _ _ _).eq)
  let f'' : FreeClassTwo n →* G := QuotientGroup.lift K f' hK
  have hf'' : Function.Surjective f'' := by
    intro x
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨QuotientGroup.mk' K ((FreeGroup.freeGroupCongr e) y),by
      change f ((FreeGroup.freeGroupCongr e).symm ((FreeGroup.freeGroupCongr e) y)) = f y
      rw [MulEquiv.symm_apply_apply]⟩
  exact ⟨⟨n,f''.ker,inferInstance⟩,⟨QuotientGroup.quotientKerEquivOfSurjective f'' hf''⟩⟩

#print axioms classTwo_catalogue_exhausts
end
end IU.Root.Ch17.JointGroups
