module
public import JointGroupsTableTensorBoundsExact
public import JointGroupsTableGroupMatchExact
public import JointGroupsGuestCenterExact
public import JointGroupsGlobalAlternationExact
public import JointGroupsBoundedCodeExact

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev TableTensorGroup {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] {b : Cardinal.{u}}
    (H : TableCode (ULift.{u} Bool) b) (read : Bits.{u} → D) :=
  PairingGroup (passiveTensor (E:=SmallDivisible b) (tableReceivingForm H read))

theorem tableTensorGroup_card {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hd : Cardinal.mk D ≤ 2 ^ ℵ₀) (H : TableCode (ULift.{u} Bool) b)
    (read : Bits.{u} → D) : Cardinal.mk (TableTensorGroup H read) ≤ b ^ ℵ₀ := by
  let k := b ^ (ℵ₀ : Cardinal.{u})
  have hk := hb.trans (le_countable_power b)
  have hD : Cardinal.mk D ≤ k := hd.trans (Cardinal.power_le_power_right
    (((by simp : (2 : Cardinal.{u}) ≤ ℵ₀)).trans hb))
  have hS : Cardinal.mk (SmallDivisible b) ≤ k :=
    (smallDivisible_card hb).trans_le (le_countable_power b)
  let e : TableTensorGroup H read ≃
      (SequenceQuotient (TableAxisL H) × SequenceQuotient (TableAxisR H)) × (D × SmallDivisible b) :=
    ⟨fun p => ((p.left,p.right),p.center),fun p => ⟨p.1.1,p.1.2,p.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr e,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul'
    ((mul_le_mul' (tableAxisL_sequence_card hb H) (tableAxisR_sequence_card hb H)).trans_eq
      (Cardinal.mul_eq_self hk))
    ((mul_le_mul' hD hS).trans_eq (Cardinal.mul_eq_self hk))).trans_eq (Cardinal.mul_eq_self hk)

def tableTensorGroupCode {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hd : Cardinal.mk D ≤ 2 ^ ℵ₀) (H : TableCode (ULift.{u} Bool) b)
    (read : Bits.{u} → D) : DerivedCode (Multiplicative D) (b ^ ℵ₀) :=
  let size := tableTensorGroup_card hb hd H read
  let h := PairingGroup.passive_derived_fits (E:=SmallDivisible b) (tableReceivingForm H read)
  ⟨⟨normalGroup _ size, normalGroup_classTwo size PairingGroup.classTwo⟩,
    normalGroup_derivedFits size h.choose h.choose_spec⟩

theorem guest_size_of_boundedCode {a : Cardinal.{u}} (G : BoundedGroup a) :
    Cardinal.mk G.verts ≤ a :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a)

theorem temporary_group_of_cyclic_stages {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hab : a ≤ b)
    (hd : Cardinal.mk D ≤ 2 ^ ℵ₀) (code : D → Bits.{u}) (read : Bits.{u} → D)
    (hcr : Function.LeftInverse read code) (G : DerivedCode (Multiplicative D) a)
    (Q :
      letI := G.val.val.group
      letI := centerQuotientCommGroup G.val.property
      Σ S : AdditiveStages (Additive (CenterQuotient G.val.val.verts)),
        StageCyclicPresentation (Additive (CenterQuotient G.val.val.verts)) S a) :
    ∃ A : TableCode (ULift.{u} Bool) a, ∀ H : TableCode (ULift.{u} Bool) b, TableReceives A H →
      G.val.val.receives (tableTensorGroupCode hb hd H read).val.val := by
  let : Group G.val.val.verts := G.val.val.group
  let : CommGroup (CenterQuotient G.val.val.verts) := centerQuotientCommGroup G.val.property
  let f := G.property.choose
  have hf : Function.Injective f := G.property.choose_spec
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier G.val.property
    ((guest_size_of_boundedCode G.val.val).trans hab) f hf
  let c := commutatorForm G.val.property f
  obtain ⟨t,ht⟩ := Q.2.split_alternating c (commutatorForm_alternating G.val.property f)
  refine ⟨Q.2.dataTable ha code t,?_⟩
  intro H hH
  obtain ⟨l,r,hl,_,hr⟩ := tableReceivingForm_recovers ha Q.2 code read hcr t H hH
  let T := tableReceivingForm H read
  have hr' (a b : Additive (CenterQuotient G.val.val.verts)) :
      T (l a) (r b) - T (l b) (r a) = c a b := by
    rw [hr a b,hr b a,ht]
  obtain ⟨g,hg⟩ := pairing_lifts_matching_group G.val.property f s hs hsd T l r hl hr'
  let hsize := tableTensorGroup_card hb hd H read
  let : Group (normalGroup (TableTensorGroup H read) hsize).verts :=
    (normalGroup (TableTensorGroup H read) hsize).group
  let e := normalGroupIso hsize
  exact ⟨e.toMonoidHom.comp g, e.injective.comp hg⟩

#print axioms tableTensorGroup_card
#print axioms temporary_group_of_cyclic_stages
end
end IU.Root.Ch17.JointGroups
