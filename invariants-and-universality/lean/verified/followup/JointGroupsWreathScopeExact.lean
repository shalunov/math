module
public import JointGroupsWreathQuotientDetectorExact

@[expose] public section
open scoped Classical Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def BoundedGroup.isClassTwoExtension {a θ : Cardinal.{u}} (G : BoundedGroup a)
    (F : Set (BoundedGroup θ)) : Prop :=
  letI := G.group
  ∃ V : F, letI := V.val.group
           ∃ π : G.verts →* V.val.verts, Function.Surjective π ∧ ClassTwo π.ker

abbrev ClassTwoExtensionCode {θ : Cardinal.{u}} (F : Set (BoundedGroup θ)) (a : Cardinal.{u}) :=
  {G : BoundedGroup a // G.isClassTwoExtension F}

def QuotientFamilyCover {θ : Cardinal.{u}} (F : Set (BoundedGroup θ)) (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : F) => G.val.receives H.val) q

def ExtensionExternalCover {θ : Cardinal.{u}} (F : Set (BoundedGroup θ))
    (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ClassTwoExtensionCode F a) (H : BoundedGroup b) => G.val.receives H) q

def ExtensionInternalCover {θ : Cardinal.{u}} (F : Set (BoundedGroup θ))
    (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ClassTwoExtensionCode F a) (H : ClassTwoExtensionCode F b) => G.val.receives H.val) q

theorem extension_external_of_internal {θ a b q : Cardinal.{u}} {F : Set (BoundedGroup θ)} :
    ExtensionInternalCover F a b q → ExtensionExternalCover F a b q :=
  cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q

theorem classTwo_ker_comp_of_injective {A B C : Type u} [Group A] [Group B] [Group C]
    (f : A →* B) (p : B →* C) (hf : Function.Injective f) (hp : ClassTwo p.ker) :
    ClassTwo (p.comp f).ker := by
  let g : (p.comp f).ker →* p.ker :=
    (f.comp (p.comp f).ker.subtype).codRestrict _ (fun x => x.property)
  exact classTwo_of_embedding g
    (fun _ _ h => Subtype.ext (hf (congrArg (fun z : p.ker => z.val) h))) hp

theorem normalization_classTwoQuotient {θ a : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    {G : Type u} [Group G] (hG : Cardinal.mk G ≤ a) (V : F)
    (π : letI := V.val.group; G →* V.val.verts)
    (hπ : letI := V.val.group; Function.Surjective π)
    (hK : letI := V.val.group; ClassTwo π.ker) :
    (normalGroup G hG).isClassTwoExtension F := by
  let _ : Group (normalGroup G hG).verts := (normalGroup G hG).group
  let _ : Group V.val.verts := V.val.group
  let e := normalGroupIso hG
  exact ⟨V,π.comp e.symm.toMonoidHom,hπ.comp e.symm.surjective,
    classTwo_ker_comp_of_injective e.symm.toMonoidHom π e.symm.injective hK⟩

theorem product_snd_ker_classTwo {A B : Type u} [Group A] [Group B] (hc : ClassTwo A) :
    ClassTwo (MonoidHom.snd A B).ker := by
  let f := (MonoidHom.fst A B).comp (MonoidHom.snd A B).ker.subtype
  have hf : Function.Injective f := by
    intro x y h
    have hx : x.val.2 = 1 := MonoidHom.mem_ker.mp x.property
    have hy : y.val.2 = 1 := MonoidHom.mem_ker.mp y.property
    exact Subtype.ext (Prod.ext h (hx.trans hy.symm))
  exact classTwo_of_embedding f hf hc

section ProductTest
variable {θ a : Cardinal.{u}} {F : Set (BoundedGroup θ)} (ha : ℵ₀ ≤ a) (hθa : θ ≤ a)
variable (V : F) (A : ClassTwoCode a)
local instance sourceClassTwoExtensionGroup : Group A.val.verts := A.val.group
local instance quotientClassTwoExtensionGroup : Group V.val.verts := V.val.group

include ha hθa in
theorem classTwo_product_test_card : Cardinal.mk (A.val.verts × V.val.verts) ≤ a := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' (bounded_group_carrier_le A.val)
    ((bounded_group_carrier_le V.val).trans hθa)).trans_eq (Cardinal.mul_eq_self ha)

def classTwoProductTest : ClassTwoExtensionCode F a :=
  let hc := classTwo_product_test_card ha hθa V A
  ⟨normalGroup _ hc,normalization_classTwoQuotient hc V (MonoidHom.snd _ _)
    (fun q => ⟨(1,q),rfl⟩) (product_snd_ker_classTwo A.property)⟩

theorem classTwo_product_test_reads {b : Cardinal.{u}} (H : BoundedGroup b) :
    (classTwoProductTest ha hθa V A).val.receives H → A.val.receives H := by
  let _ : Group H.verts := H.group
  let X := normalGroup _ (classTwo_product_test_card ha hθa V A)
  let _ : Group (normalGroup (A.val.verts × V.val.verts) (classTwo_product_test_card ha hθa V A)).verts :=
    (normalGroup _ (classTwo_product_test_card ha hθa V A)).group
  intro h
  have h' : X.receives H := h
  obtain ⟨f,hf⟩ := h'
  let e := normalGroupIso (classTwo_product_test_card ha hθa V A)
  let i : A.val.verts →* A.val.verts × V.val.verts := (MonoidHom.id _).prod 1
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  exact ⟨f.comp (e.toMonoidHom.comp i), hf.comp (e.injective.comp hi)⟩

end ProductTest

theorem classTwo_external_of_extension_external {θ a b q : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (ha : ℵ₀ ≤ a) (hθa : θ ≤ a) (hF : F.Nonempty) :
    ExtensionExternalCover F a b q → ClassTwoExternalCover a b q := by
  obtain ⟨V,hV⟩ := hF
  exact cofinalAt_of_coding (classTwoProductTest ha hθa ⟨V,hV⟩) id
    (fun A H h => classTwo_product_test_reads ha hθa ⟨V,hV⟩ A H h) q

section WreathTest
variable {θ a : Cardinal.{u}} {F : Set (BoundedGroup θ)} (hθ : ℵ₀ ≤ θ) (hθa : θ ≤ a) (V : F)
local instance wreathTestQuotient : Group V.val.verts := V.val.group

include hθ hθa in
theorem wreath_test_card : Cardinal.mk (WreathQuotientWitness V.val.verts) ≤ a :=
  (wreath_witness_card hθ (bounded_group_carrier_le V.val)).trans hθa

def wreathQuotientTest : ClassTwoExtensionCode F a :=
  let hc := wreath_test_card hθ hθa V
  ⟨normalGroup _ hc,normalization_classTwoQuotient hc V wreathWitnessProjection
    wreathWitnessProjection_surj wreathWitnessProjection_classTwo⟩

theorem wreath_test_reads {b : Cardinal.{u}} (H : ClassTwoExtensionCode F b) :
    (wreathQuotientTest hθ hθa V).val.receives H.val →
    V.val.receives H.property.choose.val := by
  let _ : Group H.val.verts := H.val.group
  let R : F := H.property.choose
  let _ : Group R.val.verts := R.val.group
  obtain ⟨π,hπ,hc⟩ := H.property.choose_spec
  let X := normalGroup _ (wreath_test_card hθ hθa V)
  let _ : Group (normalGroup (WreathQuotientWitness V.val.verts) (wreath_test_card hθ hθa V)).verts :=
    (normalGroup _ (wreath_test_card hθ hθa V)).group
  intro h
  have h' : X.receives H.val := h
  obtain ⟨f,hf⟩ := h'
  let e := normalGroupIso (wreath_test_card hθ hθa V)
  let g := f.comp e.toMonoidHom
  have hg : Function.Injective g := hf.comp e.injective
  exact ⟨(π.comp g).comp wreathWitnessTop,
    wreathWitness_top_detected (π.comp g) (classTwo_ker_comp_of_injective g π hg hc)⟩

end WreathTest

theorem quotient_family_of_extension_internal {θ a b q : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (hθ : ℵ₀ ≤ θ) (hθa : θ ≤ a) :
    ExtensionInternalCover F a b q → QuotientFamilyCover F q :=
  cofinalAt_of_coding (wreathQuotientTest hθ hθa)
    (fun H => H.property.choose) (fun V H h => wreath_test_reads hθ hθa V H h) q

#print axioms quotient_family_of_extension_internal
end
end IU.Root.Ch17.JointGroups
