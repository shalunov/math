module
public import JointGroupsFiniteCoverExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cofinalAt_budget_mono {A B : Type u} {R : A → B → Prop} {p q : Cardinal.{u}}
    (h : p ≤ q) : CofinalAt R p → CofinalAt R q :=
  fun ⟨S,hS,hcov⟩ => ⟨S,hS.trans h,hcov⟩

theorem cofinalAt_one_le {A B : Type u} {R : A → B → Prop} {q : Cardinal.{u}}
    (a : A) (h : CofinalAt R q) : 1 ≤ q := by
  obtain ⟨S,hS,hcov⟩ := h
  obtain ⟨b,hb,_⟩ := hcov a
  have hh : Cardinal.mk S ≠ 0 := Cardinal.mk_ne_zero_iff.mpr ⟨⟨b,hb⟩⟩
  exact (Cardinal.one_le_iff_ne_zero.mpr hh).trans hS

theorem joint_group_upper_from_receivers {I : Type u} (J : ExceptionIdeal I) {D : Type u}
    [Group D] {a b c : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i)
    (ask : ∀ i, DerivedCode D (a i) → TableCode (ULift.{u} Bool) (a i))
    (read : ∀ i, TableCode (ULift.{u} Bool) (b i) → DerivedCode D (c i))
    (hread : ∀ i G T, TableReceives (ask i G) T → G.val.val.receives (read i T).val.val)
    {p m : Cardinal.{u}} (hB : TableCover J (fun _ => ULift.{u} Bool) a b p)
    (hM : SetCover J (fun i => (c i).ord.ToType) a b m) :
    groupCoverInternal J D a b (max p m) := by
  let q := max p m
  have hmake : ∀ r, TableCover J (fun _ => ULift.{u} Bool) a b r →
      groupCoverInternal J D a c r := fun r h => joint_cover_of_coding J ask read hread r h
  by_cases hi : ℵ₀ ≤ q
  · exact groupCoverInternal_trim J hb (Cardinal.mul_eq_self hi).le
      (hmake q (cofinalAt_budget_mono (le_max_left _ _) hB))
      (cofinalAt_budget_mono (le_max_right _ _) hM)
  · have hsmall : q < ℵ₀ := lt_of_not_ge hi
    have hB₁ := tableCover_finite_single J (fun _ => ULift.{u} Bool) hb
      ((le_max_left p m).trans_lt hsmall) hB
    have hM₁ := setCover_finite_single J (fun i => (c i).ord.ToType) hb
      ((le_max_right p m).trans_lt hsmall) hM
    have hq : 1 ≤ q := (cofinalAt_one_le (fun i =>
      (⟨∅,∅,fun x _ => False.elim x.property⟩ : TableCode (ULift.{u} Bool) (a i))) hB).trans
        (le_max_left p m)
    exact cofinalAt_budget_mono hq (groupCoverInternal_trim J hb (by simp) (hmake 1 hB₁) hM₁)

#print axioms joint_group_upper_from_receivers
end
end IU.Root.Ch17.JointGroups
