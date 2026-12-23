module
public import ShkarinActualGuestFamilyExact

@[expose] public section
open scoped Classical Cardinal Topology
open Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure ShkarinHost where
  carrier : Type
  group : Group carrier
  topology : TopologicalSpace carrier
  topological : letI := group; letI := topology; IsTopologicalGroup carrier
  separated : letI := topology; T2Space carrier
  separable : letI := topology; TopologicalSpace.SeparableSpace carrier
  metrizable : letI := topology; TopologicalSpace.MetrizableSpace carrier
  torsionFree : letI := group; IsMulTorsionFree carrier

def ShkarinHost.isAbelian (H : ShkarinHost) : Prop :=
  letI := H.group
  IsMulCommutative H.carrier

def ShkarinHost.receives (G H : ShkarinHost) : Prop :=
  letI := G.group
  letI := G.topology
  letI := H.group
  letI := H.topology
  ∃ f : G.carrier →* H.carrier, Topology.IsEmbedding f

theorem shkarin_second_countable_card {A : Type} [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] : Cardinal.mk A ≤ 𝔠 := by
  obtain ⟨U,hU,hNot,hB⟩ := TopologicalSpace.exists_countable_basis A
  let f (a : A) : Set U := {V | a ∈ V.val}
  have hi : Function.Injective f := by
    intro a b he
    by_contra hn
    obtain ⟨S,T,hS,hT,ha,hb,hdis⟩ := t2_separation hn
    obtain ⟨V,hV,ha',hVS⟩ := hB.exists_subset_of_mem_open ha hS
    have hV' : (⟨V,hV⟩ : U) ∈ f a := ha'
    rw [he] at hV'
    exact (Set.disjoint_left.mp hdis) (hVS hV') hb
  exact (Cardinal.mk_le_of_injective hi).trans ((Cardinal.mk_set.trans_le
    (Cardinal.power_le_power_left (by simp) (Cardinal.mk_le_aleph0_iff.mpr hU))).trans_eq rfl)

theorem ShkarinHost.secondCountable (H : ShkarinHost) :
    letI := H.topology
    SecondCountableTopology H.carrier := by
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : TopologicalSpace.SeparableSpace H.carrier := H.separable
  let _ : TopologicalSpace.MetrizableSpace H.carrier := H.metrizable
  let _ : UniformSpace H.carrier := TopologicalSpace.pseudoMetrizableSpaceUniformity H.carrier
  let := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated H.carrier
  exact UniformSpace.secondCountable_of_separable H.carrier

theorem ShkarinHost.card_le (H : ShkarinHost) : Cardinal.mk H.carrier ≤ 𝔠 := by
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : T2Space H.carrier := H.separated
  let _ : SecondCountableTopology H.carrier := H.secondCountable
  exact shkarin_second_countable_card

def ShkarinCore.hostReceiveParam (C : ShkarinCore) (H : ShkarinHost) (b : C.Param) : Prop :=
  letI := H.group
  letI := H.topology
  ∃ f : C.mulGuest b →* H.carrier, Topology.IsEmbedding f

theorem ShkarinCore.denseCore_card (C : ShkarinCore) : Cardinal.mk C.denseCore ≤ ℵ₀ :=
  Cardinal.mk_range_le.trans_eq Cardinal.mk_nat

theorem ShkarinCore.one_host_receives_le (C : ShkarinCore) (H : ShkarinHost) :
    Cardinal.mk {b : C.Param | C.hostReceiveParam H b} ≤ 𝔠 := by
  let _ : Group H.carrier := H.group
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : IsTopologicalGroup H.carrier := H.topological
  let _ : T2Space H.carrier := H.separated
  let _ : IsMulTorsionFree H.carrier := H.torsionFree
  let I := {b : C.Param | C.hostReceiveParam H b}
  have hs (b : I) : ∃ f : C.mulGuest b.val →* H.carrier, Topology.IsEmbedding f := b.property
  choose f hf using hs
  let e (b : I) : C.denseCore → H.carrier := fun x => f b (Set.inclusion (C.core_in_guest b.val) x)
  have hi : Function.Injective e := by
    intro b d he
    apply Subtype.ext
    by_contra hn
    obtain ⟨x,y,hxy,h₂⟩ := C.different_double hn
    let _ : T2Space (Multiplicative ShkarinAmbient) := (inferInstance : T2Space ShkarinAmbient)
    exact shk_dense_core_different_double (show Dense C.denseCore from C.dense)
      (C.core_in_guest b.val) (C.core_in_guest d.val) (hf b) (hf d) (congrFun he) hxy h₂
  refine (Cardinal.mk_le_of_injective hi).trans ?_
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  exact (((Cardinal.power_le_power_right H.card_le).trans
    (Cardinal.power_le_power_left (ne_of_gt Cardinal.continuum_pos) C.denseCore_card))).trans_eq
      Cardinal.continuum_power_aleph0

theorem ShkarinCore.host_family_lower (C : ShkarinCore) {I : Type} (H : I → ShkarinHost)
    (h : ∀ b : C.Param, ∃ i, C.hostReceiveParam (H i) b) : 2 ^ (𝔠 : Cardinal) ≤ Cardinal.mk I := by
  have hu : (⋃ i, {b : C.Param | C.hostReceiveParam (H i) b}) = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ b,fun _ => Set.mem_iUnion.mpr (h b)⟩
  have hm : 2 ^ (𝔠 : Cardinal) ≤ Cardinal.mk I * 𝔠 := by
    have hU := Cardinal.mk_iUnion_le (fun i => {b : C.Param | C.hostReceiveParam (H i) b})
    rw [hu,Cardinal.mk_univ,C.param_card] at hU
    exact hU.trans (mul_le_mul' le_rfl (ciSup_le' (fun i => C.one_host_receives_le (H i))))
  by_contra hh
  exact (Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le)
    (lt_of_not_ge hh) (Cardinal.cantor _)).not_ge hm

#print axioms ShkarinCore.host_family_lower
end
end IU.Root.Ch17.JointGroups
