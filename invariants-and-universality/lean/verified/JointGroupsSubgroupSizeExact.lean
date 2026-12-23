module
public import JointGroupsBoundedCodeExact
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem subgroup_closure_card_le {G : Type u} [Group G] {s : Set G} {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hs : Cardinal.mk s ≤ b) : Cardinal.mk (Subgroup.closure s) ≤ b := by
  rw [FreeGroup.closure_eq_range]
  let f : FreeGroup s →* G := FreeGroup.lift ((↑) : s → G)
  have h : Cardinal.mk (s × Bool) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_bool,Cardinal.lift_ofNat]
    exact (mul_le_mul' hs (((by simp : (2 : Cardinal.{u}) ≤ ℵ₀)).trans hb)).trans_eq
      (Cardinal.mul_eq_self hb)
  have hmk : Function.Surjective (FreeGroup.mk (α:=s)) :=
    fun x => Quot.inductionOn x (fun l => ⟨l,rfl⟩)
  exact ((Cardinal.mk_le_of_surjective f.rangeRestrict_surjective).trans
    (Cardinal.mk_le_of_surjective hmk)).trans ((Cardinal.mk_list_le_max _).trans (max_le hb h))

theorem ClassTwo.subgroup {G : Type u} [Group G] (hG : ClassTwo G) (S : Subgroup G) : ClassTwo S := by
  intro x a b
  exact Subtype.ext (by
    change S.subtype (x * ⁅a,b⁆) = S.subtype (⁅a,b⁆ * x)
    simp only [map_mul,map_commutatorElement]
    exact (hG x a b).eq)

def subgroupDerivedMap {G : Type u} [Group G] (S : Subgroup G) : commutator S →* commutator G :=
  ((S.subtype).comp (commutator S).subtype).codRestrict _ (fun x => by
    have h₁ := show (S.subtype x.val) ∈ (commutator S).map S.subtype from ⟨x.val,x.property,rfl⟩
    rw [map_commutator_eq] at h₁
    exact Subgroup.commutator_mono le_top le_top h₁)

theorem subgroupDerivedMap_injective {G : Type u} [Group G] (S : Subgroup G) :
    Function.Injective (subgroupDerivedMap S) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : commutator G => x.val) h))

#print axioms subgroup_closure_card_le
#print axioms subgroupDerivedMap_injective
end
end IU.Root.Ch17.JointGroups
