module
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
open scoped Classical Topology
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem shkDense_in_subtype {X : Type u} [TopologicalSpace X]
    {A D : Set X} (hD : Dense D) (hDA : D ⊆ A) :
    DenseRange (Set.inclusion hDA) := by
  have hImg : (Subtype.val : A → X) '' Set.range (Set.inclusion hDA) = D := by
    ext x
    exact ⟨fun ⟨z,⟨y,hy⟩,hz⟩ =>
      (show y.val = x from (congrArg Subtype.val hy).trans hz) ▸ y.property,
      fun hx => ⟨⟨x,hDA hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩⟩
  exact (Topology.IsInducing.subtypeVal.dense_iff).mpr (fun _ => hImg.symm ▸ hD _)

theorem shkDense_agreement {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {D : Set X} (hD : Dense D) {A : Set X} (hDA : D ⊆ A) {p q : A → Y}
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ d : D, p (Set.inclusion hDA d) = q (Set.inclusion hDA d)) :
    p = q := by
  funext x
  have hsub : Set.range (Set.inclusion hDA) ⊆ {z : A | p z = q z} := by
    rintro _ ⟨d,rfl⟩
    exact he d
  exact closure_minimal hsub (isClosed_eq hp hq) (shkDense_in_subtype hD hDA x)

theorem shkCommonValue_in_intersection {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {D A B : Set X} (hD : Dense D) (hDA : D ⊆ A) (hDB : D ⊆ B)
    {f : A → Y} {g : B → Y} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ d : D, f (Set.inclusion hDA d) = g (Set.inclusion hDB d))
    {x : A} {y : B} (hxy : x.val = y.val) : f x = g y := by
  let p (z : (A ∩ B : Set X)) := f (Set.inclusion Set.inter_subset_left z)
  let q (z : (A ∩ B : Set X)) := g (Set.inclusion Set.inter_subset_right z)
  have hp : Continuous p := hf.comp (continuous_subtype_val.subtype_mk _)
  have hq : Continuous q := hg.comp (continuous_subtype_val.subtype_mk _)
  let hDU : D ⊆ A ∩ B := fun z hz => ⟨hDA hz,hDB hz⟩
  have hh := shkDense_agreement hD hDU hp hq he
  have hh' := congrFun hh (⟨x.val,x.property,hxy.symm ▸ y.property⟩ : (A ∩ B : Set X))
  change f x = g ⟨x.val,hxy.symm ▸ y.property⟩ at hh'
  exact hh'.trans (congrArg g (Subtype.ext hxy))

theorem shkCommonEmbeddingValue_unique {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {D A B : Set X} (hD : Dense D) (hDA : D ⊆ A) (hDB : D ⊆ B)
    {f : A → Y} {g : B → Y} (hf : Topology.IsEmbedding f) (hg : Continuous g)
    (he : ∀ d : D, f (Set.inclusion hDA d) = g (Set.inclusion hDB d))
    {x : A} {y : B} (hxy : f x = g y) : x.val = y.val := by
  let E := hf.toHomeomorph
  let P : Set X := {z | ∃ h : z ∈ B, g ⟨z,h⟩ ∈ Set.range f}
  have hPB : P ⊆ B := fun _ h => h.choose
  have hDP : D ⊆ P := fun z hz => ⟨hDB hz,⟨⟨z,hDA hz⟩,he ⟨z,hz⟩⟩⟩
  let gt : P → Set.range f := fun z => ⟨g ⟨z.val,hPB z.property⟩,z.property.choose_spec⟩
  have hg' : Continuous gt := (hg.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let a : P → X := fun z => (E.symm (gt z)).val
  have ha : Continuous a := continuous_subtype_val.comp (E.symm.continuous.comp hg')
  have h : a = Subtype.val := shkDense_agreement hD hDP ha continuous_subtype_val (by
    intro d
    have ht : gt (Set.inclusion hDP d) = E (Set.inclusion hDA d) := Subtype.ext (he d).symm
    change (E.symm (gt (Set.inclusion hDP d))).val = d.val
    rw [ht,E.symm_apply_apply])
  let z : P := ⟨y.val,⟨y.property,⟨x,hxy⟩⟩⟩
  have hz : gt z = E x := Subtype.ext hxy.symm
  have hh := congrFun h z
  change (E.symm (gt z)).val = y.val at hh
  rwa [hz,E.symm_apply_apply] at hh

theorem shk_closure_commutes {H : Type u} [Mul H] [TopologicalSpace H] [T2Space H] [ContinuousMul H]
    {S : Set H} (h : ∀ x ∈ S, ∀ y ∈ S, Commute x y) {x y : H}
    (hx : x ∈ closure S) (hy : y ∈ closure S) : Commute x y := by
  have hA : ∀ z ∈ S, Commute x z := fun z hz =>
    closure_minimal (fun w hw => (h w hw z hz).eq)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hx
  exact closure_minimal (fun z hz => (hA z hz).eq)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hy

theorem shk_dense_core_different_double {A : Type u} {H : Type v}
    [CommGroup A] [TopologicalSpace A] [T2Space A] [Group H] [TopologicalSpace H] [T2Space H]
    [ContinuousMul H] [IsMulTorsionFree H]
    {B C : Subgroup A} {D : Set A} (hD : Dense D) (hDB : D ⊆ B) (hDC : D ⊆ C)
    {f : B →* H} {g : C →* H} (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (he : ∀ d : D, f (Set.inclusion hDB d) = g (Set.inclusion hDC d))
    {x : B} {y : C} (hne : x.val ≠ y.val) (h₂ : (x^2).val = (y^2).val) : False := by
  let S := Set.range (fun d : D => f (Set.inclusion hDB d))
  have hs : S = Set.range (fun d : D => g (Set.inclusion hDC d)) :=
    congrArg Set.range (funext he)
  have hx : f x ∈ closure S := by
    have hh := mem_closure_image hf.continuous.continuousAt (shkDense_in_subtype hD hDB x)
    rwa [← Set.range_comp] at hh
  have hy : g y ∈ closure S := by
    have hh := mem_closure_image hg.continuous.continuousAt (shkDense_in_subtype hD hDC y)
    rw [← Set.range_comp] at hh
    change g y ∈ closure (Set.range (fun d : D => g (Set.inclusion hDC d))) at hh
    rwa [← hs] at hh
  have hC := shk_closure_commutes (S:=S) (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (Commute.all _ _).map f) hx hy
  have hsys := shkCommonValue_in_intersection hD hDB hDC hf.continuous hg.continuous he h₂
  rw [map_pow,map_pow] at hsys
  have hxy := eq_of_pow_eq_pow_of_commute (by decide : (2 : ℕ) ≠ 0) hC hsys
  exact hne (shkCommonEmbeddingValue_unique hD hDB hDC hf hg.continuous he hxy)

#print axioms shk_dense_core_different_double
end
end IU.Root.Ch17.JointGroups
