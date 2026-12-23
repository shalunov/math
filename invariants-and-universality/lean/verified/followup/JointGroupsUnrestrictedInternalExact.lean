module
public import JointGroupsBoundedTensorLowerExact
public import JointGroupsWeakGroupExact
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal DirectSum Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def ClassTwoInternalCover (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ClassTwoCode a) (H : ClassTwoCode b) => G.val.receives H.val) q

def ClassTwoExternalCover (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ClassTwoCode a) (H : BoundedGroup b) => G.val.receives H) q

theorem classTwoExternal_of_internal {a b q : Cardinal.{u}} :
    ClassTwoInternalCover a b q → ClassTwoExternalCover a b q :=
  cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q

theorem classTwoInternal_reads_integral_rectangles {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (q : Cardinal.{u}) : ClassTwoInternalCover a b q → BoundedTensorCover 0 a b q := by
  let read (H : ClassTwoCode b) :=
    letI := H.val.group
    boundedTensorRead H.val H.property (fun x => pow_zero x) (ha.trans hab)
  exact cofinalAt_of_coding (fun A : BoundedTensorCode a 0 =>
      (⟨(tensorGuestDerived A ha).val,(tensorGuestDerived A ha).property.1⟩ : ClassTwoCode a))
    read (fun A H h => normalPaddedGuest_reads_tensor A H.val H.property (fun x => pow_zero x) ha hab h) q

section Host
variable {b : Cardinal.{u}} (H : BoundedTensorCode b 0) (hb : ℵ₀ ≤ b)
local instance classTwoRectL : AddCommGroup H.left.verts := H.left.agroup
local instance classTwoRectR : AddCommGroup H.right.verts := H.right.agroup
local instance classTwoRectD : AddCommGroup H.color.verts := H.color.agroup

def classTwoHostOutput : H.color.verts →+ SmallDivisible b :=
  (embeds_small_divisible H.color.verts (abBounded_size H.color)).choose

theorem classTwoHostOutput_injective : Function.Injective (classTwoHostOutput H) :=
  (embeds_small_divisible H.color.verts (abBounded_size H.color)).choose_spec

def classTwoHostedRect : H.left.verts →+ H.right.verts →+ SmallDivisible b :=
  rectPostcomp (classTwoHostOutput H) H.form

abbrev ClassTwoHostedPairing :=
  PairingGroup (passiveTensor (E:=SmallDivisible b) (classTwoHostedRect H))

include hb in
theorem classTwoHostedPairing_card : Cardinal.mk (ClassTwoHostedPairing H) ≤ b := by
  let e : ClassTwoHostedPairing H ≃
      (H.left.verts × H.right.verts) × (SmallDivisible b × SmallDivisible b) :=
    ⟨fun z => ((z.left,z.right),z.center),fun z => ⟨z.1.1,z.1.2,z.2⟩,
      fun z => by cases z; rfl,fun z => by cases z; rfl⟩
  rw [Cardinal.mk_congr e]
  exact IU.Root.Packing.slot_card_pair hb
    (IU.Root.Packing.slot_card_pair hb (abBounded_size H.left) (abBounded_size H.right))
    (IU.Root.Packing.slot_card_pair hb (smallDivisible_card hb).le (smallDivisible_card hb).le)

def classTwoRectHost : ClassTwoCode b :=
  ⟨normalGroup _ (classTwoHostedPairing_card H hb),normalGroup_classTwo _ PairingGroup.classTwo⟩
end Host

theorem classTwo_requests_rectangle {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (G : ClassTwoCode a) :
    ∃ A : BoundedTensorCode a 0, ∀ H : BoundedTensorCode b 0, BoundedTensorReceives A H →
      G.val.receives (classTwoRectHost H (ha.trans hab)).val := by
  let : Group G.val.verts := G.val.group
  let : CommGroup (commutator G.val.verts) := derivedCommGroup G.property
  let : CommGroup (CenterQuotient G.val.verts) := centerQuotientCommGroup G.property
  have hk : Cardinal.mk (Additive (commutator G.val.verts)) ≤ a :=
    (Cardinal.mk_subtype_le _).trans (guest_size_of_boundedCode G.val)
  obtain ⟨d,hd⟩ := embeds_small_divisible (Additive (commutator G.val.verts)) hk
  let D : commutator G.val.verts →* Multiplicative (SmallDivisible a) := d.toMultiplicative
  have hq : Cardinal.mk (Additive (CenterQuotient G.val.verts)) ≤ a :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G.val.verts))).trans
      (guest_size_of_boundedCode G.val)
  obtain ⟨S,⟨Q⟩⟩ := abelian_has_cyclic_stages ha hq
  let c := commutatorForm G.property D
  obtain ⟨t,ht⟩ := Q.split_alternating c (commutatorForm_alternating G.property D)
  refine ⟨normalTensor (fun _ => zero_nsmul _) (fun _ => zero_nsmul _) (fun _ => zero_nsmul _)
    hq hq (smallDivisible_card ha).le t,?_⟩
  intro H hH
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  let : AddCommGroup H.color.verts := H.color.agroup
  obtain ⟨l,r,z,hl,_,hz,hm⟩ := boundedTensor_readNormalized _ _ _ _ _ _ t H hH
  let hE := (classTwoHostOutput H).comp z
  let d' : commutator G.val.verts →* Multiplicative (SmallDivisible b) := hE.toMultiplicative.comp D
  have hd' : Function.Injective d' := (classTwoHostOutput_injective H).comp (hz.comp hd)
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier G.property ((guest_size_of_boundedCode G.val).trans hab) d' hd'
  have hmatch (x y : Additive (CenterQuotient G.val.verts)) :
      classTwoHostedRect H (l x) (r y) - classTwoHostedRect H (l y) (r x) =
        commutatorForm G.property d' x y := by
    rw [commutatorForm_postcomp G.property D hE]
    change classTwoHostOutput H (H.form (l x) (r y)) - classTwoHostOutput H (H.form (l y) (r x)) = _
    rw [hm x y,hm y x]
    exact (map_sub hE _ _).symm.trans (congrArg hE (ht x y))
  obtain ⟨f,hf⟩ := pairing_lifts_matching_group G.property d' s hs hsd (classTwoHostedRect H) l r hl hmatch
  let K := normalGroup (ClassTwoHostedPairing H) (classTwoHostedPairing_card H (ha.trans hab))
  let : Group K.verts := K.group
  let e := normalGroupIso (classTwoHostedPairing_card H (ha.trans hab))
  exact ⟨e.toMonoidHom.comp f,e.injective.comp hf⟩

theorem classTwoInternal_of_integral_rectangles {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (q : Cardinal.{u}) : BoundedTensorCover 0 a b q → ClassTwoInternalCover a b q := by
  choose A hA using classTwo_requests_rectangle ha hab
  exact cofinalAt_of_coding A (fun H => classTwoRectHost H (ha.trans hab)) hA q

#print axioms classTwoInternal_reads_integral_rectangles
#print axioms classTwoInternal_of_integral_rectangles
end
end IU.Root.Ch17.JointGroups
