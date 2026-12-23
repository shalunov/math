module
public import AntonyanTailProfilesExact
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u v
namespace IU.FixedGroupHosts
noncomputable section

def ScalarGenerates {X : Type u} [TopologicalSpace X] {I : Type v}
    (f : I → X → unitInterval) : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ i : I, f i x = 1 ∧ ∀ y ∉ U, f i y = 0

theorem compactification_scalar_basis {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {J : X → Y} (hJ : Topology.IsEmbedding J) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hX : WeightAtMost X κ) :
    ∃ (I : Type u) (u : I → C(Y,unitInterval)), Cardinal.mk I ≤ κ ∧
      ScalarGenerates (fun i x => u i (J x)) := by
  obtain ⟨B,hB,hcard⟩ := hX
  let I := {p : B × B // Disjoint (closure (J '' p.2.valᶜ)) (closure (J '' p.1.val))}
  have hc (i : I) : ∃ u : C(Y,unitInterval),
      Set.EqOn u 0 (closure (J '' i.val.2.valᶜ)) ∧ Set.EqOn u 1 (closure (J '' i.val.1.val)) := by
    obtain ⟨g,hg₀,hg₁,hgr⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure i.property
    exact ⟨⟨fun y => ⟨g y,hgr y⟩,g.continuous.subtype_mk hgr⟩,
      fun _ hy => Subtype.ext (hg₀ hy),fun _ hy => Subtype.ext (hg₁ hy)⟩
  choose f hf hg using hc
  refine ⟨I,f,(Cardinal.mk_subtype_le _).trans ?_,?_⟩
  · rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact (mul_le_mul' hcard hcard).trans_eq (Cardinal.mul_eq_self hκ)
  · intro x U hU hx
    obtain ⟨V,hV,hxV,hVU⟩ := hB.exists_subset_of_mem_open hx hU
    obtain ⟨W,hW,hW'⟩ := hJ.isInducing.isOpen_iff.mp (hB.isOpen hV)
    have hxW : J x ∈ W := by
      change x ∈ J ⁻¹' W
      rwa [hW']
    obtain ⟨E,hE,hEc,hEW⟩ := exists_mem_nhds_isClosed_subset (hW.mem_nhds hxW)
    have hb : J ⁻¹' E ∈ 𝓝 x := hJ.continuous.continuousAt hE
    obtain ⟨L,⟨hL,hxL⟩,hLE⟩ := (hB.nhds_hasBasis (a := x)).mem_iff.mp hb
    have hd : Disjoint (closure (J '' Vᶜ)) (closure (J '' L)) := by
      apply Set.disjoint_left.mpr
      intro y hy hy'
      have hy₁ : y ∉ W := closure_minimal (by
        rintro _ ⟨z,hz,rfl⟩
        exact fun hz' => hz (show z ∈ V from hW' ▸ (show z ∈ J ⁻¹' W from hz'))) hW.isClosed_compl hy
      have hy₂ : y ∈ W := hEW (closure_minimal (by
        rintro _ ⟨z,hz,rfl⟩
        exact hLE hz) hEc hy')
      exact hy₁ hy₂
    let i : I := ⟨(⟨L,hL⟩,⟨V,hV⟩),hd⟩
    refine ⟨i,hg i (subset_closure ⟨x,hxL,rfl⟩),?_⟩
    intro y hy
    exact hf i (subset_closure ⟨y,fun h => hy (hVU h),rfl⟩)

theorem scalarGenerates_separates {X : Type u} [TopologicalSpace X] [T1Space X]
    {I : Type v} {f : I → X → unitInterval} (h : ScalarGenerates f) {x y : X} (hne : x ≠ y) :
    ∃ i, f i x ≠ f i y := by
  obtain ⟨i,hi,hj⟩ := h x ({y}ᶜ) isClosed_singleton.isOpen_compl hne
  refine ⟨i,?_⟩
  rw [hi,hj y (by simp)]
  exact one_ne_zero

theorem embedding_from_scalar_pullbacks {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    {I : Type v} (J : X → Y) (f : I → C(Y,unitInterval)) (hJ : Continuous J)
    (h : ScalarGenerates (fun i x => f i (J x))) : Topology.IsEmbedding J := by
  refine ⟨?_,?_⟩
  · refine ⟨le_antisymm hJ.le_induced ?_⟩
    intro U hU
    let A := {i : I | ∀ y ∉ U, f i (J y) = 0}
    let V : Set Y := ⋃ i : A, {q | 0 < f i.val q}
    have hV : IsOpen V := isOpen_iUnion fun i => (i.val |> f).continuous.isOpen_preimage _ isOpen_Ioi
    have he : J ⁻¹' V = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        by_contra hnot
        exact (lt_irrefl (0 : unitInterval)) (i.property x hnot ▸ hi)
      · intro hx
        obtain ⟨i,hi,hi'⟩ := h x U hU hx
        refine Set.mem_iUnion.mpr ⟨⟨i,hi'⟩,?_⟩
        change 0 < f i (J x)
        change f i (J x) = 1 at hi
        rw [hi]
        exact zero_lt_one
    exact isOpen_induced_iff.mpr ⟨V,hV,he⟩
  · intro x y he
    by_contra hn
    obtain ⟨i,hi⟩ := scalarGenerates_separates h hn
    exact hi (congrArg (f i) he)

#print axioms compactification_scalar_basis
#print axioms embedding_from_scalar_pullbacks
end
end IU.FixedGroupHosts
