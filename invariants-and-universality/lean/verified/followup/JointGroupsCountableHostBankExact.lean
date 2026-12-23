module
public import JointGroupsClassTwoCatalogueExact
public import JointGroupsRegularCopiesAlignmentExact
public import JointGroupsSubgroupSizeExact

@[expose] public section
open scoped Classical Cardinal
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem group_hom_countable_of_finitely_generated {G : Type u} {H : Type v}
    [Group G] [Group H] [Group.FG G] [Countable H] : Countable (G →* H) := by
  obtain ⟨S,hS,hSF⟩ := Group.fg_iff.mp (show Group.FG G from inferInstance)
  let : Finite S := hSF
  let r : (G →* H) → (S → H) := fun f x => f x
  have hi : Function.Injective r := by
    intro f g h
    apply MonoidHom.ext
    intro x
    have heq : Subgroup.closure S ≤ f.eqLocus g :=
      (Subgroup.closure_le _).mpr (fun y hy => congrFun h ⟨y,hy⟩)
    rw [hS] at heq
    exact heq (Subgroup.mem_top x)
  exact hi.countable

abbrev CatalogueTransition (i j : ClassTwoCatalogue) :=
  {f : i.GroupAt →* j.GroupAt // Function.Injective f}

def ClassTwoCountableHostGenerators : Set (Equiv.Perm ℕ) :=
  Set.range (fun g : Σ i : ClassTwoCatalogue, i.GroupAt => regularCopies g.1.GroupAt g.2) ∪
    Set.range (fun e : Σ i : ClassTwoCatalogue, Σ j : ClassTwoCatalogue, CatalogueTransition i j =>
      regularCopiesCorrection e.2.2.val e.2.2.property)

theorem countable_host_generators_countable : ClassTwoCountableHostGenerators.Countable := by
  let _ (i j : ClassTwoCatalogue) : Countable (i.GroupAt →* j.GroupAt) :=
    group_hom_countable_of_finitely_generated
  exact (Set.countable_range _).union (Set.countable_range _)

abbrev ClassTwoCountableHost := Subgroup.closure ClassTwoCountableHostGenerators

instance : Countable ClassTwoCountableHost :=
  Cardinal.mk_le_aleph0_iff.mp
    (subgroup_closure_card_le le_rfl countable_host_generators_countable.le_aleph0)

def classTwoHostRegular (i : ClassTwoCatalogue) : i.GroupAt →* ClassTwoCountableHost :=
  (regularCopies i.GroupAt).codRestrict _ (fun x => Subgroup.subset_closure (Or.inl ⟨⟨i,x⟩,rfl⟩))

def classTwoHostCorrection (i j : ClassTwoCatalogue) (f : CatalogueTransition i j) :
    ClassTwoCountableHost :=
  ⟨regularCopiesCorrection f.val f.property,Subgroup.subset_closure (Or.inr ⟨⟨i,j,f⟩,rfl⟩)⟩

theorem classTwoHostRegular_injective (i : ClassTwoCatalogue) :
    Function.Injective (classTwoHostRegular i) :=
  fun _ _ h => regularCopies_injective _ (congrArg Subtype.val h)

theorem classTwoHostCorrection_align (i j : ClassTwoCatalogue) (f : CatalogueTransition i j)
    (x : i.GroupAt) :
    MulAut.conj (classTwoHostCorrection i j f) (classTwoHostRegular j (f.val x)) =
      classTwoHostRegular i x :=
  Subtype.ext (regularCopiesCorrection_align f.val f.property x)

#print axioms classTwoHostCorrection_align
end
end IU.Root.Ch17.JointGroups
