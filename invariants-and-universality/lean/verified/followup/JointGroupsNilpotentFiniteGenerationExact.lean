module
public import JointGroupsCommutatorFormExact
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section
open scoped commutatorElement Classical
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem subgroup_fg_of_fg_abelian {G : Type u} [CommGroup G] [Group.FG G] (S : Subgroup G) : S.FG := by
  let : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  exact (Subgroup.fg_iff_add_fg S).mpr ((Submodule.fg_iff_addSubgroup_fg _).mp
    (IsNoetherian.noetherian (R:=ℤ) S.toAddSubgroup.toIntSubmodule))

theorem group_fg_of_fg_ker_range {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (hK : f.ker.FG) (hR : f.range.FG) : Group.FG G := by
  obtain ⟨K,hK,hKF⟩ := Group.fg_iff.mp hK
  obtain ⟨R,hR,hRF⟩ := Group.fg_iff.mp hR
  have hl (r : f.range) : ∃ x, f x = r.val := r.property
  choose ℓ hℓ using hl
  let T : Subgroup G := Subgroup.closure ((f.ker.subtype '' K) ∪ ℓ '' R)
  have hk : f.ker ≤ T := by
    have hm : Subgroup.closure K ≤ T.comap f.ker.subtype := (Subgroup.closure_le _).mpr
      (fun x hx => Subgroup.subset_closure (Or.inl ⟨x,hx,rfl⟩))
    rw [hK] at hm
    intro x hx
    exact hm (show (⟨x,hx⟩ : f.ker) ∈ (⊤ : Subgroup f.ker) from Subgroup.mem_top _)
  have hr : f.range ≤ T.map f := by
    have hm : Subgroup.closure R ≤ (T.map f).comap f.range.subtype := (Subgroup.closure_le _).mpr (by
      intro x hx
      exact ⟨ℓ x,Subgroup.subset_closure (Or.inr ⟨x,hx,rfl⟩),hℓ x⟩)
    rw [hR] at hm
    intro x hx
    exact hm (show (⟨x,hx⟩ : f.range) ∈ (⊤ : Subgroup f.range) from Subgroup.mem_top _)
  have htop : T = ⊤ := by rw [← Subgroup.comap_map_eq_self hk,
    le_antisymm (Subgroup.map_le_range _ _) hr, f.comap_range_self]
  exact Group.fg_iff.mpr ⟨_,htop,(hKF.image _).union (hRF.image _)⟩

theorem commutator_fg_of_classTwo {G : Type u} [Group G] [Group.FG G]
    (hg : ClassTwo G) : (commutator G).FG := by
  obtain ⟨S,hS,hSF⟩ := Group.fg_iff.mp (show Group.FG G from inferInstance)
  let U := (fun x : S × S => ⁅x.1.val,x.2.val⁆)
  let T := Subgroup.closure (Set.range U)
  have hright (a : S) (y : G) : ⁅a.val,y⁆ ∈ T := by
    let f : G →* G := ⟨⟨fun x => ⁅a.val,x⁆,commutatorElement_one_right _⟩,hg.mul_commutator_right _⟩
    have h : Subgroup.closure S ≤ T.comap f := (Subgroup.closure_le _).mpr
      (fun b hb => Subgroup.subset_closure ⟨(a,⟨b,hb⟩),rfl⟩)
    rw [hS] at h
    exact h (Subgroup.mem_top y)
  have hleft (x y : G) : ⁅x,y⁆ ∈ T := by
    let f : G →* G := ⟨⟨fun x => ⁅x,y⁆,commutatorElement_one_left _⟩,
      fun a b => hg.mul_commutator_left a b y⟩
    have h : Subgroup.closure S ≤ T.comap f := (Subgroup.closure_le _).mpr
      (fun b hb => hright ⟨b,hb⟩ y)
    rw [hS] at h
    exact h (Subgroup.mem_top x)
  have he : T = commutator G := le_antisymm
    ((Subgroup.closure_le _).mpr (fun _ ⟨_,hz⟩ => hz ▸ Subgroup.commutator_mem_commutator trivial trivial))
    (Subgroup.commutator_le.mpr (fun a _ b _ => hleft a b))
  have : Finite S := hSF
  rw [← he]
  exact Subgroup.isMulFG_iff_finite.mpr ⟨_,Set.finite_range U,rfl⟩

theorem every_subgroup_fg_of_classTwo {G : Type u} [Group G] [Group.FG G]
    (hg : ClassTwo G) (S : Subgroup G) : S.FG := by
  let K := commutator G
  have hK : K ≤ Subgroup.center G := hg.commutator_in_center
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp (hK x.property) y.val).symm) }
  let : Group.FG K := commutator_fg_of_classTwo hg
  let : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  let f : S →* Abelianization G := (Abelianization.of : G →* Abelianization G).comp S.subtype
  have hRange : f.range.FG := subgroup_fg_of_fg_abelian f.range
  let g : f.ker →* K := {
    toFun := fun x => ⟨x.val.val, by
      have hx : x.val.val ∈ (Abelianization.of : G →* Abelianization G).ker := x.property
      rwa [Abelianization.ker_of] at hx⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hg' : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : K => z.val) h))
  let : Group.FG g.range := subgroup_fg_of_fg_abelian g.range
  have hker : f.ker.FG := Group.fg_of_surjective (f := (MonoidHom.ofInjective hg').symm.toMonoidHom)
    (MonoidHom.ofInjective hg').symm.surjective
  exact group_fg_of_fg_ker_range f hker hRange

#print axioms every_subgroup_fg_of_classTwo
end
end IU.Root.Ch17.JointGroups
