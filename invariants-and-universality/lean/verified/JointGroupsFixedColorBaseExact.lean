module
public import JointGroupsSequenceMultilinearExact
public import JointGroupsCommonPureInjectiveExact
public import JointGroupsAlternatingCodesExact
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u v
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

structure FixedColorTensor (r : ℕ) (a : Cardinal.{u}) (C : Type u) [AddCommGroup C] where
  axis : Fin r → AbCode a
  tensor :
    letI : ∀ i, AddCommGroup (axis i).verts := fun i => (axis i).agroup
    MultilinearMap ℤ (fun i => (axis i).verts) C

abbrev FixedColorHost (r : ℕ) (b : Cardinal.{u}) (C : Type u) [AddCommGroup C] :=
  MultilinearMap ℤ (fun _ : Fin r => CommonSequenceGroup b) C

def FixedColorReceives {r : ℕ} {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
    (A : FixedColorTensor r a C) (H : FixedColorHost r b C) : Prop :=
  letI : ∀ i, AddCommGroup (A.axis i).verts := fun i => (A.axis i).agroup
  ∃ e : ∀ i, (A.axis i).verts →ₗ[ℤ] CommonSequenceGroup b,
    (∀ i, PureAddEmbedding (e i).toAddMonoidHom) ∧
    ∀ x, H (fun i => e i (x i)) = A.tensor x

def FixedColorCover (r : ℕ) (a b : Cardinal.{u}) (C : Type u) [AddCommGroup C] (q : Cardinal.{u}) : Prop :=
  CofinalAt (FixedColorReceives (r:=r) (a:=a) (b:=b) (C:=C)) q

theorem common_bank_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    Cardinal.mk (CyclicUniformBank b) ≤ b := by
  have h : Cardinal.mk (Slot b × ℕ) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.mk_ord_toType,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
    exact (mul_le_mul' le_rfl hb).trans_eq (Cardinal.mul_eq_self hb)
  exact cyclicSum_card_le _ hb h

theorem common_sequence_group_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    Cardinal.mk (CommonSequenceGroup b) ≤ b :=
  (sequenceQuotient_card (common_bank_card hb)).trans_eq hpow

theorem directSumOf_decidableEq_independent {I : Type u} (F : I → Type v)
    [∀ i, AddCommMonoid (F i)] (d d' : DecidableEq I) (i : I) (x : F i) :
    @DirectSum.of I F inferInstance d i x = @DirectSum.of I F inferInstance d' i x :=
  congrArg (fun eq => @DirectSum.of I F inferInstance eq i x) (Subsingleton.elim d d')

section Lower
variable {r : ℕ} {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]

abbrev FreeColorInput (a : Cardinal.{u}) := ⨁ _ : Slot a, IntCyclic 0

def colorTableGuest (ha : ℵ₀ ≤ a) (P : Array r a C) : FixedColorTensor r a C :=
  let hA : Cardinal.mk (FreeColorInput a) ≤ a := cyclicSum_card_le _ ha (Cardinal.mk_ord_toType a).le
  letI : AddCommGroup (normalAnyAb hA).verts := (normalAnyAb hA).agroup
  let h : ∃ t : MultilinearMap ℤ (fun _ : Fin r => FreeColorInput a) C,
      ∀ j, t (multicyclicGenerator (fun _ _ => 0) j) = P j :=
    finite_multicyclic_extend r (fun _ => Slot a) (fun _ _ => 0) P (fun _ _ => zero_zsmul _)
  ⟨fun _ => normalAnyAb hA,
    h.choose.compLinearMap (fun _ => (normLinear hA).symm.toLinearMap)⟩

def fixedColorArrayReader (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : FixedColorHost r b C) : Array r b C :=
  let e := toOrdinalSlots (common_sequence_group_card hb hpow)
  fun x => H (fun i => Function.invFun e (x i))

theorem fixedColorArrayReader_recovers (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (P : Array r a C) (H : FixedColorHost r b C) (h : FixedColorReceives (colorTableGuest ha P) H) :
    ArrayReceives P (fixedColorArrayReader (ha.trans hab) hpow H) := by
  let hA : Cardinal.mk (FreeColorInput a) ≤ a := cyclicSum_card_le _ ha (Cardinal.mk_ord_toType a).le
  let : AddCommGroup (normalAnyAb hA).verts := (normalAnyAb hA).agroup
  let : ∀ i, AddCommGroup ((colorTableGuest ha P).axis i).verts :=
    fun i => ((colorTableGuest ha P).axis i).agroup
  let c := toOrdinalSlots (common_sequence_group_card (ha.trans hab) hpow)
  obtain ⟨e,_,hm⟩ := h
  let g (i : Slot a) : FreeColorInput a := DirectSum.of (fun _ : Slot a => IntCyclic 0) i (intCyclicOne 0)
  let E (i : Fin r) (j : Slot a) := e i (normLinear hA (g j))
  refine ⟨fun i j => c (E i j),fun x => ?_⟩
  have hc := Function.leftInverse_invFun c.injective
  change H (fun i => Function.invFun c (c (E i (x i)))) = P x
  have hE : (fun i => Function.invFun c (c (E i (x i)))) = fun i => E i (x i) :=
    funext (fun i => hc (E i (x i)))
  rw [hE]
  have ht := hm (fun i => normLinear hA (g (x i)))
  have hv : ∃ t : MultilinearMap ℤ (fun _ : Fin r => FreeColorInput a) C,
      ∀ j, t (multicyclicGenerator (fun _ _ => 0) j) = P j :=
    finite_multicyclic_extend r (fun _ => Slot a) (fun _ _ => 0) P (fun _ _ => zero_zsmul _)
  change H (fun i => E i (x i)) = hv.choose
    (fun i => (normLinear hA).symm (normLinear hA (g (x i)))) at ht
  simp only [LinearEquiv.symm_apply_apply] at ht
  have hgen : (fun i => g (x i)) = multicyclicGenerator (fun _ _ => 0) x := by
    funext i
    unfold g multicyclicGenerator
    exact directSumOf_decidableEq_independent (fun _ : Slot a => IntCyclic 0) _ _ _ _
  rw [hgen] at ht
  exact ht.trans (hv.choose_spec x)
end Lower

#print axioms fixedColorArrayReader_recovers
end
end IU.Root.Ch17.JointGroups
