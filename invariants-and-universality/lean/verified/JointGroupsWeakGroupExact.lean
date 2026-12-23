module
public import JointGroupsWeakTensorExact
public import JointGroupsTaggedTensorExact
public import JointGroupsTemporaryGroupExact
public import JointGroupsArbitraryCyclicStagesExact

@[expose] public section
open scoped Cardinal DirectSum Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem mk_const_directSum_le {I X : Type u} [AddCommMonoid X] {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hI : Cardinal.mk I ≤ k) (hX : Cardinal.mk X ≤ k) :
    Cardinal.mk (⨁ _ : I, X) ≤ k := by
  have hp : Cardinal.mk (I × X) ≤ k := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hI hX).trans_eq (Cardinal.mul_eq_self hk)
  let e := toOrdinalSlots hp
  have : Infinite k.ord.ToType := Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType k).symm ▸ hk)
  calc
    Cardinal.mk (⨁ _ : I, X) = Cardinal.mk (I →₀ X) := Cardinal.mk_congr finsuppEquivDFinsupp.symm
    _ ≤ Cardinal.mk (Finset (I × X)) := Cardinal.mk_le_of_injective (Finsupp.graph_injective I X)
    _ ≤ Cardinal.mk (Finset k.ord.ToType) := Cardinal.mk_le_of_injective (Finset.map_injective e)
    _ = k := (Cardinal.mk_finset_of_infinite _).trans (Cardinal.mk_ord_toType _)

abbrev WordGuess (b : Cardinal.{u}) := WordGlyph.{u} → b.ord.ToType

theorem wordGuess_card (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) : Cardinal.mk (WordGuess b) ≤ b ^ ℵ₀ := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) Cardinal.mk_le_aleph0

instance sumSmallDivisibleInt {I : Type u} {b : Cardinal.{u}} :
    DivisibleBy (⨁ _ : I, SmallDivisible b) ℤ := by
  classical
  let f : (I →₀ SmallDivisible b) ≃+ (⨁ _ : I, SmallDivisible b) := finsuppAddEquivDFinsupp
  exact f.surjective.divisibleBy f (fun a n => map_zsmul f n a)

abbrev WeakJointL {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) :=
  ⨁ _ : WordGuess b, SequenceQuotient (TableAxisL (weakShadow H))

abbrev WeakJointR {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) :=
  ⨁ _ : WordGuess b, SequenceQuotient (TableAxisR (weakShadow H))

abbrev WeakJointD (b : Cardinal.{u}) := ⨁ _ : WordGuess b, SmallDivisible b

def weakCombinedForm {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) :
    WeakJointL H →+ WeakJointR H →+ WeakJointD b :=
  @taggedTensor (WordGuess b) _ _ _ _ _ _ (Classical.decEq _) (weakReceivingForm H)

set_option backward.isDefEq.respectTransparency false in
abbrev WeakReceiver {b : Cardinal.{u}} (H : TableCode b.ord.ToType b) :=
  @PairingGroup.{u,u,u} (WeakJointL H) (WeakJointR H) (WeakJointD b × SmallDivisible b)
    inferInstance inferInstance inferInstance (passiveTensor (E:=SmallDivisible b) (weakCombinedForm H))

theorem weakReceiver_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : TableCode b.ord.ToType b) :
    Cardinal.mk (WeakReceiver H) ≤ b ^ ℵ₀ := by
  have hk := hb.trans (le_countable_power b)
  have hg := wordGuess_card b hb
  have hL := mk_const_directSum_le hk hg (tableAxisL_sequence_card hb (weakShadow H))
  have hR := mk_const_directSum_le hk hg (tableAxisR_sequence_card hb (weakShadow H))
  have hS := (smallDivisible_card hb).trans_le (le_countable_power b)
  have hD := mk_const_directSum_le hk hg hS
  let E : WeakReceiver H ≃ (WeakJointL H × WeakJointR H) × (WeakJointD b × SmallDivisible b) :=
    ⟨fun a => ((a.left,a.right),a.center),fun a => ⟨a.1.1,a.1.2,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr E,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' ((mul_le_mul' hL hR).trans_eq (Cardinal.mul_eq_self hk))
    ((mul_le_mul' hD hS).trans_eq (Cardinal.mul_eq_self hk))).trans_eq (Cardinal.mul_eq_self hk)

def weakReceiverCode {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : TableCode b.ord.ToType b) :
    ClassTwoCode (b ^ ℵ₀) :=
  ⟨normalGroup _ (weakReceiver_card hb H),normalGroup_classTwo _ PairingGroup.classTwo⟩

@[instance_reducible] def derivedCommGroup {G : Type u} [Group G] (hG : ClassTwo G) :
    CommGroup (commutator G) where
  __ := (inferInstance : Group (commutator G))
  mul_comm := fun x y => Subtype.ext
    (Subgroup.mem_center_iff.mp (hG.commutator_in_center y.property) x.val)

theorem commutatorForm_postcomp {G D E : Type u} [Group G] [AddCommGroup D] [AddCommGroup E]
    (hG : ClassTwo G) (f : commutator G →* Multiplicative D) (g : D →+ E)
    (a b : Additive (CenterQuotient G)) :
    commutatorForm hG (g.toMultiplicative.comp f) a b = g (commutatorForm hG f a b) := by
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a.toMul
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) b.toMul
  rw [show a = Additive.ofMul (x : CenterQuotient G) from hx.symm,
    show b = Additive.ofMul (y : CenterQuotient G) from hy.symm,commutatorForm_on,commutatorForm_on]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem weak_request_receiving_group {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hab : a ≤ b)
    (G : ClassTwoCode a) :
    ∃ A : TableCode a.ord.ToType a, ∀ H : TableCode b.ord.ToType b, WeakTableReceives A H →
      G.val.receives (weakReceiverCode hb H).val := by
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
  refine ⟨Q.weakDataTable ha t,?_⟩
  intro H hH
  obtain ⟨tag,E,l,r,hl,_,hm⟩ := weakReceivingForm_recovers ha Q t H hH
  let : DecidableEq (WordGuess b) := Classical.decEq _
  let hE : SmallDivisible a →+ WeakJointD b :=
    (DirectSum.of (fun _ : WordGuess b => SmallDivisible b) tag).comp (Finsupp.embDomain.addMonoidHom E)
  let d' : commutator G.val.verts →* Multiplicative (WeakJointD b) := hE.toMultiplicative.comp D
  have hdi : Function.Injective d' := (DirectSum.of_injective tag).comp
    ((Finsupp.embDomain_injective E).comp hd)
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier G.property
    ((guest_size_of_boundedCode G.val).trans hab) (D:=WeakJointD b) d' hdi
  let l' := (DirectSum.of (fun _ : WordGuess b => SequenceQuotient (TableAxisL (weakShadow H))) tag).comp l
  let r' := (DirectSum.of (fun _ : WordGuess b => SequenceQuotient (TableAxisR (weakShadow H))) tag).comp r
  have hl' : Function.Injective l' := (DirectSum.of_injective tag).comp hl
  have hmatch (x y : Additive (CenterQuotient G.val.verts)) :
      weakCombinedForm H (l' x) (r' y) - weakCombinedForm H (l' y) (r' x) =
        commutatorForm G.property d' x y := by
    rw [commutatorForm_postcomp G.property D hE]
    change (taggedTensor (weakReceivingForm H)) (DirectSum.of _ tag (l x)) (DirectSum.of _ tag (r y)) -
      (taggedTensor (weakReceivingForm H)) (DirectSum.of _ tag (l y)) (DirectSum.of _ tag (r x)) = _
    rw [taggedTensor_diagonal,taggedTensor_diagonal,hm x y,hm y x]
    change hE (t x y) - hE (t y x) = hE (c x y)
    exact (map_sub hE _ _).symm.trans (congrArg (fun z => hE z) (ht x y))
  obtain ⟨f,hf⟩ := pairing_lifts_matching_group G.property d' s hs hsd (weakCombinedForm H) l' r' hl' hmatch
  let size := weakReceiver_card hb H
  let : Group (normalGroup (WeakReceiver H) size).verts := (normalGroup (WeakReceiver H) size).group
  let norm := normalGroupIso size
  exact ⟨norm.toMonoidHom.comp f,norm.injective.comp hf⟩

#print axioms weakReceiver_card
#print axioms weak_request_receiving_group
end
end IU.Root.Ch17.JointGroups
