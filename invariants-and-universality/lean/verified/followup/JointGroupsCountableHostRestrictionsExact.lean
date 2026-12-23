module
public import JointGroupsCountableHostAssemblyExact
public import JointGroupsTensorContinuumExact
public import JointGroupsTablesTensorsGroupsExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem countable_classTwo_external_one_host :
    ClassTwoExternalCover (ℵ₀ : Cardinal.{u}) ℵ₀ 1 := by
  let X := ULift.{u} ClassTwoCountableHost
  have hX : Cardinal.mk X ≤ (ℵ₀ : Cardinal.{u}) := Cardinal.mk_le_aleph0
  let H := normalGroup X hX
  refine ⟨{H},(Cardinal.mk_singleton H).le,fun G => ⟨H,Set.mem_singleton _,?_⟩⟩
  let _ : Group G.val.verts := G.val.group
  let _ : Group H.verts := H.group
  let _ : Countable G.val.verts := Cardinal.mk_le_aleph0_iff.mp
    ((Cardinal.mk_subtype_le (· ∈ G.val.verts)).trans_eq (Cardinal.mk_ord_toType ℵ₀))
  have hg : ClassTwo G.val.verts := G.property
  obtain ⟨f,hf⟩ := countable_classTwo_into_fixed_host hg
  let l : ClassTwoCountableHost ≃* X := MulEquiv.ulift.symm
  let e := normalGroupIso hX
  exact ⟨e.toMonoidHom.comp (l.toMonoidHom.comp f), e.injective.comp (l.injective.comp hf)⟩

theorem weak_array_countable_pos (r : ℕ) : 1 ≤ WeakArrayNumber r (ℵ₀ : Cardinal.{u}) ℵ₀ := by
  let hS : {q | WeakArrayCover r (ℵ₀ : Cardinal.{u}) ℵ₀ q}.Nonempty :=
    weakArray_cover_nonempty le_rfl le_rfl
  obtain ⟨F,hF,h⟩ := csInf_mem hS
  obtain ⟨s⟩ := slot_nonempty (show (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ from le_rfl)
  obtain ⟨T,hT,_⟩ := h (fun _ => s)
  exact (Cardinal.mk_singleton T).ge.trans (Cardinal.mk_le_mk_of_subset
    (Set.singleton_subset_iff.mpr hT) |>.trans hF)

/-- Proposition 15.4.6 (uni:count), both countable internal/external scopes and the
arbitrary infinite two-horizon continuum lower bound. -/
theorem why_host_restrictions_matter :
    ClassTwoExternalNumber (ℵ₀ : Cardinal.{u}) ℵ₀ = 1 ∧
    WeakArrayNumber 2 (ℵ₀ : Cardinal.{u}) ℵ₀ = 1 ∧
    ClassTwoInternalNumber (ℵ₀ : Cardinal.{u}) ℵ₀ = 2 ^ ℵ₀ ∧
    MultiTensorNumber 2 (ℵ₀ : Cardinal.{u}) ℵ₀ = 2 ^ ℵ₀ ∧
    (∀ r : ℕ, 2 ≤ r → MultiTensorNumber r (ℵ₀ : Cardinal.{u}) ℵ₀ = 2 ^ ℵ₀) ∧
    (∀ (r : ℕ), 2 ≤ r → ∀ {a b : Cardinal.{u}}, ℵ₀ ≤ a → a ≤ b → b < (2 : Cardinal.{u}) ^ ℵ₀ →
      (2 : Cardinal.{u}) ^ ℵ₀ ≤ MultiTensorNumber r a b) := by
  have he : ClassTwoExternalNumber (ℵ₀ : Cardinal.{u}) ℵ₀ ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) countable_classTwo_external_one_host
  have hg := classTwo_numbers_always (a:=(ℵ₀ : Cardinal.{u})) (b:=ℵ₀) le_rfl le_rfl
  have hw := weak_array_countable_pos.{u} 2
  have ht := integral_tensor_countable_continuum.{u} 2 le_rfl
  exact ⟨le_antisymm he (hw.trans hg.1),le_antisymm (hg.1.trans he) hw,hg.2.2.trans ht,ht,
    integral_tensor_countable_continuum,fun _ hr _ _ ha hab hb =>
      continuum_lower_for_integral_tensors hr ha hab hb⟩

#print axioms why_host_restrictions_matter
end
end IU.Root.Ch17.JointGroups
