module
public import JointGroupsWreathScopeExact

@[expose] public section
open scoped Classical Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem classTwo_kernel_normalizable {G Q : Type u} [Group G] [Group Q] {a : Cardinal.{u}}
    (hG : Cardinal.mk G ≤ a) (p : G →* Q) : Cardinal.mk p.ker ≤ a :=
  (Cardinal.mk_subtype_le _).trans hG

theorem wreath_embedding_through_receivers {G Q A R : Type u} [Group G] [Group Q] [Group A] [Group R]
    {p : G →* Q} (hp : Function.Surjective p) {f : p.ker →* A} (hf : Function.Injective f)
    {i : Q →* R} (hi : Function.Injective i) :
    ∃ h : G →* RightWreath A R, Function.Injective h := by
  let e := RightWreath.regularExtensionEmbedding p _ hp.hasRightInverse.choose_spec
  have he : Function.Injective e := RightWreath.regularExtensionEmbedding_injective _ _ _
  let g := RightWreath.relayEmbedding f i hi
  exact ⟨g.comp e,(RightWreath.relayEmbedding_injective hf hi).comp he⟩

theorem cover_classTwo_kernel {a b : Cardinal.{u}} {G Q : Type u} [Group G] [Group Q]
    {p : G →* Q} (hG : Cardinal.mk G ≤ a) (hc : ClassTwo p.ker)
    {L : Set (ClassTwoCode b)}
    (hL : ∀ A : ClassTwoCode a, ∃ U ∈ L, A.val.receives U.val) :
    ∃ H : L, letI := H.val.val.group
              ∃ f : p.ker →* H.val.val.verts, Function.Injective f := by
  let ha := classTwo_kernel_normalizable hG p
  let X := normalGroup p.ker ha
  let _ : Group X.verts := X.group
  obtain ⟨H,hH,f,hf⟩ := hL ⟨X,normalGroup_classTwo ha hc⟩
  let _ : Group H.val.verts := H.val.group
  let e := normalGroupIso ha
  exact ⟨⟨H,hH⟩,f.comp e.toMonoidHom,hf.comp e.injective⟩

section Pair
variable {θ b : Cardinal.{u}} {F : Set (BoundedGroup θ)}
variable (hb : ℵ₀ ≤ b) (hθb : θ ≤ b) (hp : b ^ θ = b) (H : ClassTwoCode b) (V : F)
local instance kernelRecipientGroup : Group H.val.verts := H.val.group
local instance quotientRecipientGroup : Group V.val.verts := V.val.group

include hb hθb hp in
theorem wreath_internal_host_card :
    Cardinal.mk (RightWreath H.val.verts V.val.verts) ≤ b :=
  rightWreath_card_le hb hθb hp (bounded_group_carrier_le H.val) (bounded_group_carrier_le V.val)

def wreathInternalHost : ClassTwoExtensionCode F b :=
  let h := wreath_internal_host_card hb hθb hp H V
  ⟨normalGroup _ h,normalization_classTwoQuotient h V RightWreath.project
    RightWreath.project_surjective (RightWreath.projectKer_classTwo H.property)⟩

end Pair

theorem extension_internal_cover_of_pairs {θ a b q r : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (hb : ℵ₀ ≤ b) (hθb : θ ≤ b) (hp : b ^ θ = b)
    (hA : ClassTwoInternalCover a b q) (hQ : QuotientFamilyCover F r) :
    ExtensionInternalCover F a b (q*r) := by
  obtain ⟨L,hL,hK⟩ := hA
  obtain ⟨M,hM,hR⟩ := hQ
  let bank (p : L × M) := wreathInternalHost hb hθb hp p.1.val p.2.val
  refine ⟨Set.range bank,Cardinal.mk_range_le.trans ?_,?_⟩
  · rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_le_mul' hL hM
  · intro G
    let _ : Group G.val.verts := G.val.group
    obtain ⟨V,p,hs,hc⟩ := G.property
    let _ : Group V.val.verts := V.val.group
    obtain ⟨H,f,hf⟩ := cover_classTwo_kernel (p:=p) (bounded_group_carrier_le G.val) hc hK
    let _ : Group H.val.val.verts := H.val.val.group
    obtain ⟨Q,hQ,i,hi⟩ := hR V
    let _ : Group Q.val.verts := Q.val.group
    obtain ⟨g,hg⟩ := wreath_embedding_through_receivers hs hf hi
    let hY := wreath_internal_host_card hb hθb hp H.val Q
    let _ : Group (normalGroup (RightWreath H.val.val.verts Q.val.verts) hY).verts :=
      (normalGroup _ hY).group
    let e := normalGroupIso (wreath_internal_host_card hb hθb hp H.val Q)
    exact ⟨bank (H,⟨Q,hQ⟩),⟨_,rfl⟩,e.toMonoidHom.comp g,e.injective.comp hg⟩

def QuotientCodeRange {θ : Cardinal.{u}} (F : Set (BoundedGroup θ)) :=
  Set.range (fun (V : F) => boundedGroupMultiplicationCode V.val)

def quotientCodeIndex {θ : Cardinal.{u}} {F : Set (BoundedGroup θ)} (V : F) :
    QuotientCodeRange F :=
  ⟨boundedGroupMultiplicationCode V.val,⟨V,rfl⟩⟩

def quotientCodeRepresentative {θ : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (c : QuotientCodeRange F) : F := c.property.choose

theorem quotientCodeRepresentative_isom {θ : Cardinal.{u}} {F : Set (BoundedGroup θ)} (V : F) :
    let _ : Group V.val.verts := V.val.group
    let R := quotientCodeRepresentative (quotientCodeIndex V)
    let _ : Group R.val.verts := R.val.group
    Nonempty (V.val.verts ≃* R.val.verts) :=
  boundedGroupMultiplicationCode_same ((quotientCodeIndex V).property.choose_spec).symm

theorem quotientCodeRange_card {θ : Cardinal.{u}} {F : Set (BoundedGroup θ)} (hθ : ℵ₀ ≤ θ) :
    Cardinal.mk (QuotientCodeRange F) ≤ 2 ^ θ :=
  (Cardinal.mk_set_le _).trans (multiplication_code_ambient_le hθ)

section Pool
variable {θ b : Cardinal.{u}} (F : Set (BoundedGroup θ)) (H : ClassTwoCode b)

abbrev ExternalWreathFactor (c : QuotientCodeRange F) :=
  RightWreath H.val.verts (quotientCodeRepresentative c).val.verts

instance exactExternalWreathFactorGroup (c : QuotientCodeRange F) : Group (ExternalWreathFactor F H c) := by
  letI := H.val.group
  letI := (quotientCodeRepresentative c).val.group
  change Group (RightWreath H.val.verts (quotientCodeRepresentative c).val.verts)
  infer_instance

include F H in
theorem externalWreathPool_card (hθ : ℵ₀ ≤ θ) (hθb : θ ≤ b) (hp : b ^ θ = b) :
    Cardinal.mk (SmallGroupJoin (ExternalWreathFactor F H)) ≤ b := by
  have hb := hθ.trans hθb
  refine smallGroupJoin_card _ hb ((quotientCodeRange_card hθ).trans ?_) (fun c => ?_)
  · exact (Cardinal.power_le_power_right
      (((by simp : (2 : Cardinal.{u}) ≤ ℵ₀)).trans hb)).trans_eq hp
  · let _ : Group H.val.verts := H.val.group
    let _ : Group (quotientCodeRepresentative c).val.verts := (quotientCodeRepresentative c).val.group
    exact rightWreath_card_le hb hθb hp (bounded_group_carrier_le H.val)
      (bounded_group_carrier_le (quotientCodeRepresentative c).val)

def externalWreathPool (hθ : ℵ₀ ≤ θ) (hθb : θ ≤ b) (hp : b ^ θ = b) : BoundedGroup b :=
  normalGroup _ (externalWreathPool_card F H hθ hθb hp)

end Pool

theorem extension_external_cover_of_kernel_cover {θ a b q : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (hθ : ℵ₀ ≤ θ) (hθb : θ ≤ b) (hp : b ^ θ = b) (hA : ClassTwoInternalCover a b q) :
    ExtensionExternalCover F a b q := by
  obtain ⟨L,hL,hK⟩ := hA
  let bank (H : L) := externalWreathPool F H.val hθ hθb hp
  refine ⟨Set.range bank,Cardinal.mk_range_le.trans hL,?_⟩
  intro G
  let _ : Group G.val.verts := G.val.group
  obtain ⟨V,p,hs,hc⟩ := G.property
  let _ : Group V.val.verts := V.val.group
  obtain ⟨H,f,hf⟩ := cover_classTwo_kernel (p:=p) (bounded_group_carrier_le G.val) hc hK
  let _ : Group H.val.val.verts := H.val.val.group
  let c := quotientCodeIndex V
  let R := quotientCodeRepresentative c
  let _ : Group R.val.verts := R.val.group
  obtain ⟨i⟩ := quotientCodeRepresentative_isom V
  obtain ⟨g,hg⟩ := wreath_embedding_through_receivers (i:=i.toMonoidHom) hs hf i.injective
  let j := smallGroupJoinIn (ExternalWreathFactor F H.val) c
  let hB := externalWreathPool_card F H.val hθ hθb hp
  let _ : Group (normalGroup (SmallGroupJoin (ExternalWreathFactor F H.val)) hB).verts :=
    (normalGroup _ hB).group
  let e := normalGroupIso (externalWreathPool_card F H.val hθ hθb hp)
  exact ⟨bank H,⟨H,rfl⟩,e.toMonoidHom.comp (j.comp g),
    e.injective.comp ((smallGroupJoinIn_injective _ _).comp hg)⟩

#print axioms extension_internal_cover_of_pairs
#print axioms extension_external_cover_of_kernel_cover
end
end IU.Root.Ch17.JointGroups
