module
public import JointGroupsDivisibleExtendExact
public import JointGroupsCommutatorFormExact

@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

@[instance_reducible] def centralSubgroupCommGroup {H : Type u} [Group H] (D : Subgroup H)
    (hD : D ≤ Subgroup.center H) : CommGroup D where
  __ := (inferInstance : Group D)
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp (hD y.property) x.val)

/-- Lifting by a central correction (15.4.2, uni:lift). The receiving
central subgroup is arbitrary divisible and need not exhaust the center.
The output embedding agrees with the given center embedding and induces
exactly the given quotient embedding. -/
theorem central_correction_lifting_exact {G H : Type u} [Group G] [Group H]
    (hG : ClassTwo G) (D : Subgroup H) (hD : D ≤ Subgroup.center H)
    (hDiv : DivisibleBy (Additive D) ℤ) :
    letI := Subgroup.normal_of_le_center hD
    ∀ (s : Subgroup.center G →* D) (j : CenterQuotient G →* H ⧸ D),
      Function.Injective s → Function.Injective j →
      (∀ (g₁ g₂ : G) (h₁ h₂ : H), j (g₁ : CenterQuotient G) = (h₁ : H ⧸ D) →
        j (g₂ : CenterQuotient G) = (h₂ : H ⧸ D) →
        (s ⟨⁅g₁,g₂⁆,Subgroup.mem_center_iff.mpr (fun z => (hG z g₁ g₂).eq)⟩).val = ⁅h₁,h₂⁆) →
      ∃ f : G →* H, Function.Injective f ∧
        (∀ g : G, (f g : H ⧸ D) = j (g : CenterQuotient G)) ∧
        (∀ z : Subgroup.center G, f z = (s z).val) := by
  intro s j hs hj compatibility
  let : D.Normal := Subgroup.normal_of_le_center hD
  let : CommGroup D := centralSubgroupCommGroup D hD
  let : DivisibleBy (Additive D) ℤ := hDiv
  let p := QuotientGroup.mk' D
  let q := QuotientGroup.mk' (Subgroup.center G)
  apply lift_by_central_correction s hs D.subtype Subtype.val_injective
    (by simpa only [Subgroup.range_subtype] using hD) p (QuotientGroup.mk'_surjective D)
    (by rw [QuotientGroup.ker_mk',Subgroup.range_subtype]) (j.comp q) ?_ ?_
    (canRetractAbelian_of_divisible D)
  · ext x
    change j (q x) = 1 ↔ _
    rw [← map_one j,hj.eq_iff]
    exact QuotientGroup.eq_one_iff x
  · intro g₁ g₂ h₁ h₂ h₁' h₂'
    exact ⟨⟨⁅g₁,g₂⁆,Subgroup.mem_center_iff.mpr (fun z => (hG z g₁ g₂).eq)⟩,rfl,
      compatibility g₁ g₂ h₁ h₂ h₁' h₂'⟩

#print axioms central_correction_lifting_exact
end
end IU.Root.Ch17.JointGroups
