module
public import JointGroupsSubgroupSizeExact

@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def groupCoverInternal {I : Type u} (J : ExceptionIdeal I) (D : Type u) [Group D]
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (G : DerivedCode D (a i)) (H : DerivedCode D (b i)) =>
    G.val.val.receives H.val.val) q

def trimGenerators {b c : Cardinal.{u}} (H : BoundedGroup c)
    (s : SmallSubset c.ord.ToType b) : Set H.verts :=
  Subtype.val ⁻¹' s.val

theorem trimGenerators_card {b c : Cardinal.{u}} (H : BoundedGroup c)
    (s : SmallSubset c.ord.ToType b) : Cardinal.mk (trimGenerators H s) ≤ b :=
  (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans s.property

def trimGroup {D : Type u} [Group D] {b c : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (H : DerivedCode D c) (s : SmallSubset c.ord.ToType b) : DerivedCode D b :=
  let : Group H.val.val.verts := H.val.val.group
  let S := Subgroup.closure (trimGenerators H.val.val s)
  let hS := subgroup_closure_card_le hb (trimGenerators_card H.val.val s)
  let H₀ := normalGroup S hS
  let f := H.property.choose
  ⟨⟨H₀,normalGroup_classTwo hS (H.val.property.subgroup S)⟩,
    normalGroup_derivedFits hS (f.comp (subgroupDerivedMap S))
      (H.property.choose_spec.comp (subgroupDerivedMap_injective S))⟩

theorem trimGroup_receives {D : Type u} [Group D] {a b c : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (G : DerivedCode D a) (H : DerivedCode D c) (s : SmallSubset c.ord.ToType b)
    (f : letI := G.val.val.group; letI := H.val.val.group; G.val.val.verts →* H.val.val.verts)
    (hf : Function.Injective f) (hs : ∀ x, (f x).val ∈ s.val) :
    G.val.val.receives (trimGroup hb H s).val.val := by
  let : Group G.val.val.verts := G.val.val.group
  let : Group H.val.val.verts := H.val.val.group
  let S := Subgroup.closure (trimGenerators H.val.val s)
  let hS := subgroup_closure_card_le hb (trimGenerators_card H.val.val s)
  change letI := (normalGroup S hS).group
    ∃ g : G.val.val.verts →* (normalGroup S hS).verts, Function.Injective g
  let : Group (normalGroup S hS).verts := (normalGroup S hS).group
  let ff : G.val.val.verts →* S := f.codRestrict S (fun x => Subgroup.subset_closure (hs x))
  let e := normalGroupIso hS
  exact ⟨e.toMonoidHom.comp ff, e.injective.comp (fun x y h => hf (congrArg Subtype.val h))⟩

theorem groupCoverInternal_trim {I : Type u} (J : ExceptionIdeal I) {D : Type u} [Group D]
    {a b c : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i)
    {q : Cardinal.{u}} (hq : q*q ≤ q)
    (hTemp : groupCoverInternal J D a c q)
    (hMenu : SetCover J (fun i => (c i).ord.ToType) a b q) :
    groupCoverInternal J D a b q := by
  classical
  rcases hTemp with ⟨UT,hUT,hT⟩
  rcases hMenu with ⟨UM,hUM,hM⟩
  let join (p : UT × UM) (i : I) := trimGroup (hb i) (p.1.val i) (p.2.val i)
  refine ⟨Set.range join,Cardinal.mk_range_le.trans ?_,?_⟩
  · rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hUT hUM).trans hq
  · intro g
    obtain ⟨T,hTm,hTg⟩ := hT g
    let F (i : I) := ((g i).val.val).receives (T i).val.val
    let pick (i : I) (h : F i) := h.choose
    let imgs (i : I) : SmallSubset (c i).ord.ToType (a i) :=
      if h : F i then
        ⟨Set.range (fun x => (pick i h x).val),
          Cardinal.mk_range_le.trans
            ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType _))⟩
      else ⟨∅,by simp⟩
    obtain ⟨M,hMm,hMg⟩ := hM imgs
    refine ⟨join (⟨T,hTm⟩,⟨M,hMm⟩),⟨_,rfl⟩,?_⟩
    apply J.downward (t:={i | ¬F i} ∪ {i | ¬ (imgs i).val ⊆ (M i).val}) ?_ (J.union_mem hTg hMg)
    intro i hi
    by_cases h : F i
    · right
      intro hm
      exact hi (trimGroup_receives (hb i) (g i) (T i) (M i) (pick i h)
        (by exact h.choose_spec) (fun x => hm (by
          have he : (imgs i).val = Set.range (fun x => (pick i h x).val) := by simp [imgs,h]
          rw [he]
          exact ⟨x,rfl⟩)))
    · exact Or.inl h

#print axioms groupCoverInternal_trim
end
end IU.Root.Ch17.JointGroups
