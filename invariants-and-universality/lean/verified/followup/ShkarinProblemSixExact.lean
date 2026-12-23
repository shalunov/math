module
public import ShkarinHostFamilyUpperExact

@[expose] public section
open scoped Classical Cardinal Topology
open Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

def ShkarinCore.guestHost (C : ShkarinCore) (b : C.Param) : ShkarinHost := by
  let X := C.mulGuest b
  let _ : T2Space (Multiplicative ShkarinAmbient) := (inferInstance : T2Space ShkarinAmbient)
  let _ : TopologicalSpace.MetrizableSpace (Multiplicative ShkarinAmbient) :=
    (inferInstance : TopologicalSpace.MetrizableSpace ShkarinAmbient)
  let _ : SecondCountableTopology (Multiplicative ShkarinAmbient) := shkarinAmbient_secondCountable
  let _ : IsTopologicalGroup (Multiplicative ShkarinAmbient) :=
    { toContinuousMul := inferInstance, toContinuousInv := inferInstance }
  let e := (shkCircleGuest_free C.shift (C.bits b)).symm.toMultiplicative
  have hfree : IsMulTorsionFree X := e.injective.isMulTorsionFree e.toMonoidHom
  let _ : SecondCountableTopology ↥(X : Set (Multiplicative ShkarinAmbient)) :=
    TopologicalSpace.Subtype.secondCountableTopology (X : Set (Multiplicative ShkarinAmbient))
  have hs : TopologicalSpace.SeparableSpace ↥(X : Set (Multiplicative ShkarinAmbient)) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hm : TopologicalSpace.MetrizableSpace ↥(X : Set (Multiplicative ShkarinAmbient)) :=
    TopologicalSpace.MetrizableSpace.subtype (X : Set (Multiplicative ShkarinAmbient))
  exact ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,hs,hm,hfree⟩

theorem ShkarinCore.guestHost_abelian (C : ShkarinCore) (b : C.Param) : (C.guestHost b).isAbelian := by
  change IsMulCommutative (C.mulGuest b)
  exact IsMulCommutative.of_comm mul_comm

theorem ShkarinCore.host_internal_collection_lower (C : ShkarinCore) {I : Type} (H : I → ShkarinHost)
    (hCov : ∀ G : ShkarinHost, G.isAbelian → ∃ i, G.receives (H i)) :
    2 ^ (𝔠 : Cardinal.{0}) ≤ Cardinal.mk I :=
  C.host_family_lower H (fun b => hCov (C.guestHost b) (C.guestHost_abelian b))

theorem shkarin_internal_cover_attained :
    ∃ (I : Type) (H : I → ShkarinHost), Cardinal.mk I = 2 ^ (𝔠 : Cardinal.{0}) ∧
      (∀ i, (H i).isAbelian) ∧ (∀ G : ShkarinHost, G.isAbelian → ∃ i, G.receives (H i)) := by
  obtain ⟨I,H,h₁,h₂,h₃⟩ := shkarin_internal_cover_upper
  obtain ⟨C⟩ := shkarinCore_exists
  exact ⟨I,H,le_antisymm h₁ (C.host_internal_collection_lower H h₃),h₂,h₃⟩

theorem shkarin_no_universal_abelian_host :
    ¬∃ H : ShkarinHost, ∀ G : ShkarinHost, G.isAbelian → G.receives H := by
  rintro ⟨H,hH⟩
  obtain ⟨C⟩ := shkarinCore_exists
  have h := C.host_internal_collection_lower (fun _ : Unit => H) (fun G hg => ⟨(),hH G hg⟩)
  rw [Cardinal.mk_unit] at h
  exact (Cardinal.one_lt_aleph0.trans
      (Cardinal.aleph0_le_continuum.trans_lt (Cardinal.cantor _))).not_ge h

/-- Theorem 17.9.7 (uni:shkarin:torsionfree). The one fixed compact metric abelian completion
    is the circle times the two-element group. Dense free abelian guests already force the
    same lower bound against arbitrary separable metrizable torsion-free (possibly nonabelian)
    hosts. -/
theorem shkarin_problem_six :
    (∃ (I : Type) (H : I → ShkarinHost), Cardinal.mk I = 2 ^ (𝔠 : Cardinal.{0}) ∧
      (∀ i, (H i).isAbelian) ∧ (∀ G : ShkarinHost, G.isAbelian → ∃ i, G.receives (H i))) ∧
    (∀ (I : Type) (H : I → ShkarinHost),
      (∀ G : ShkarinHost, G.isAbelian → ∃ i, G.receives (H i)) → 2 ^ (𝔠 : Cardinal.{0}) ≤ Cardinal.mk I) ∧
    ∃ C : ShkarinCore,
      Cardinal.mk C.Param = 2 ^ (𝔠 : Cardinal.{0}) ∧
      (∀ b : C.Param, Dense (C.addGuest b : Set ShkarinAmbient) ∧
        Nonempty ((ShkarinGood →₀ ℤ) ≃+ C.addGuest b)) ∧
      (∀ (I : Type) (H : I → ShkarinHost),
        (∀ b : C.Param, ∃ i, C.hostReceiveParam (H i) b) → 2 ^ (𝔠 : Cardinal.{0}) ≤ Cardinal.mk I) := by
  obtain ⟨C⟩ := shkarinCore_exists
  exact ⟨shkarin_internal_cover_attained,fun _ H h => C.host_internal_collection_lower H h,
    C,C.param_card,fun b => ⟨C.guest_dense b,⟨shkCircleGuest_free C.shift (C.bits b)⟩⟩,
      fun _ H h => C.host_family_lower H h⟩

#print axioms shkarin_problem_six
#print axioms shkarin_no_universal_abelian_host
end
end IU.Root.Ch17.JointGroups
