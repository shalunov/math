module
public import JointGroupsEmbedSmallDivisibleExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem fixed_center_carrier {A D : Type u} [AddCommGroup A] [AddCommGroup D] [DivisibleBy D ℤ]
    {b : Cardinal.{u}} (hA : Cardinal.mk A ≤ b) (C : AddSubgroup A)
    (t : C →+ D) (ht : Function.Injective t) :
    ∃ s : A →+ D × SmallDivisible b, Function.Injective s ∧ ∀ c : C, s c = (t c,0) := by
  obtain ⟨u,hu⟩ := divisible_extend_subgroup C t
  let q := QuotientAddGroup.mk' C
  have hcard : Cardinal.mk (A ⧸ C) ≤ b :=
    (Cardinal.mk_le_of_surjective (QuotientAddGroup.mk'_surjective C)).trans hA
  obtain ⟨v,hv⟩ := embeds_small_divisible _ hcard
  let s := u.prod (v.comp q)
  refine ⟨s,(injective_iff_map_eq_zero s).mpr ?_,?_⟩
  · intro a ha
    have hq : q a = 0 := hv (by
      rw [map_zero]
      exact congrArg Prod.snd ha)
    have hC : a ∈ C := (QuotientAddGroup.eq_zero_iff a).mp hq
    let c : C := ⟨a,hC⟩
    have htc : t c = 0 := (hu c).symm.trans (congrArg Prod.fst ha)
    have hc : c = 0 := ht (htc.trans (map_zero t).symm)
    exact congrArg Subtype.val hc
  · intro c
    apply Prod.ext (hu c)
    change v (q c) = 0
    rw [show q c = 0 from (QuotientAddGroup.eq_zero_iff _).mpr c.property,map_zero]

#print axioms fixed_center_carrier
end
end IU.Root.Ch17.JointGroups
