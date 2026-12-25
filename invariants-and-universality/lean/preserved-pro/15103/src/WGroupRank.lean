import JointGroupsSubgroupSizeExact
import JointGroupsCommutatorFormExact
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
The ambient group need not have bounded exponent. For a finite set of
generators we read *all* columns of the diagonal at once. The image is
finitely generated abelian and killed by p because each column is read
against an element killed by p. The other case uses the published
cardinal bound on a generated subgroup.
-/

namespace Width
open Cardinal IU.Root.Ch17.JointGroups
open scoped commutatorElement
universe u v

theorem no_small_diagonal {I : Type u} [Infinite I] {Q : Type v} [Group Q]
    (two : ∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1)
    {s : Set Q} (small : lift.{u} #s < lift.{v} #I)
    (X Y : I → Q) (mem : ∀ i, X i ∈ Subgroup.closure s)
    (diag : ∀ i, ⁅X i,Y i⁆ ≠ 1) (off : ∀ i j, i ≠ j → ⁅X i,Y j⁆ = 1)
    {p : ℕ} (hp : 0 < p) (pow : ∀ i, Y i ^ p = 1) : False := by
  let x : I → Subgroup.closure s := fun i => ⟨X i, mem i⟩
  have separate (i j : I) (h : ⁅X i,Y j⁆ = ⁅X j,Y j⁆) : i = j := by
    by_contra hne
    exact diag j (h.symm.trans (off i j hne))
  rcases finite_or_infinite s with fin | inf
  · have h : ClassTwo Q := fun z a b =>
      (commutatorElement_eq_one_iff_mul_comm.mp (two a b z)).symm
    let _ : CommGroup (Subgroup.center Q) :=
      { (inferInstance : Group (Subgroup.center Q)) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
    let F : Subgroup.closure s →* (I → Subgroup.center Q) :=
      { toFun := fun a i => ⟨⁅a.val,Y i⁆, Subgroup.mem_center_iff.mpr (fun z => (h z _ _).eq)⟩
        map_one' := funext fun i => Subtype.ext (commutatorElement_one_left (Y i))
        map_mul' := fun a b => funext fun i =>
          Subtype.ext (h.mul_commutator_left a.val b.val (Y i)) }
    have : Group.FG (Subgroup.closure s) := (Group.fg_iff_subgroup_fg _).mpr
      ((Subgroup.fg_iff _).mpr ⟨s, rfl, Set.finite_coe_iff.mp fin⟩)
    have : Group.FG F.range := Group.fg_of_surjective F.rangeRestrict_surjective
    have : Finite F.range := by
      apply CommGroup.finite_of_fg_isMulTorsion
      intro a
      obtain ⟨a, rfl⟩ := F.rangeRestrict_surjective a
      apply isOfFinOrder_iff_pow_eq_one.mpr
      refine ⟨p, hp, Subtype.ext (funext fun i => Subtype.ext ?_)⟩
      change ⁅a.val,Y i⁆ ^ p = 1
      let R : Q →* Q :=
        { toFun := fun y => ⁅a.val,y⁆
          map_one' := commutatorElement_one_right _
          map_mul' := h.mul_commutator_right _ }
      change R (Y i) ^ p = 1
      rw [← map_pow, pow, map_one]
    have inj : Function.Injective (fun i => F.rangeRestrict (x i)) :=
      fun i j e => separate i j (congrArg (fun z : F.range => (z.val j).val) e)
    exact Finite.false (Finite.of_injective _ inj)
  · have inj : Function.Injective x :=
      fun i j e => separate i j (congrArg (fun z : Subgroup.closure s => ⁅z.val,Y j⁆) e)
    exact small.not_ge ((lift_mk_le_lift_mk_of_injective inj).trans
      (lift_le.mpr (subgroup_closure_card_le (aleph0_le_mk s) le_rfl)))

end Width
