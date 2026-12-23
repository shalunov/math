module
public import JointGroupsFactorialStagesExact
public import JointGroupsFreeBasisExact
public import JointGroupsFreeSectionExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem factorialStage_splits {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}
    {e : A →+ SmallDivisible b} (he : Function.Injective e) (n : ℕ) :
    ∃ (J : Type u) (K : AddSubgroup ((factorialStages e).level n)),
      Nonempty ((K × (J →₀ ℤ)) ≃+ (factorialStages e).level n) ∧
      Cardinal.mk J ≤ b ∧ ∀ x : K, n.factorial • x = 0 := by
  let p := factorialStageProjection e n
  let J := FreePivotIndex p.range
  let F := freeSubgroupOfIntegralFinsupp p.range
  let P := F.symm.toAddMonoidHom.comp p.rangeRestrict
  have hs : Function.Surjective P := F.symm.surjective.comp p.rangeRestrict_surjective
  obtain ⟨s,hs⟩ := freeQuotient_section P hs
  refine ⟨J,P.ker,⟨splitAbelianQuotient P s hs⟩,
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b),?_⟩
  intro x
  have h : F.symm (p.rangeRestrict x.val) = 0 := AddMonoidHom.mem_ker.mp x.property
  have hp : p.rangeRestrict x.val = 0 := F.symm.injective (h.trans (map_zero F.symm).symm)
  have hp₀ : x.val ∈ p.ker := AddMonoidHom.mem_ker.mpr (congrArg Subtype.val hp)
  exact Subtype.ext (factorialStageProjection_kernel he n x.val hp₀)

#print axioms factorialStage_splits
end
end IU.Root.Ch17.JointGroups
