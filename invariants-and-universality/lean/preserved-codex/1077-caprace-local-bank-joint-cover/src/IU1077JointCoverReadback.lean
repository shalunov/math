import IU1077JointCover
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Forward descent and literal endpoint readback for one actual block. -/
theorem local_joint_readback (u : D.Face) :
    (∀ i j, D.LocalJoin u i j →
      D.joint (D.offset u.val + i.val) = D.joint (D.offset u.val + j.val)) ∧
    (∀ j : D.LocalCorner u,
      D.localToJoint u (D.localClass u j) = D.joint (D.offset u.val + j.val) ∧
      D.localToJoint u (D.localClass u (D.localNext u j)) =
        D.joint (D.offset u.val + j.val + 1) ∧
      D.joint (D.offset u.val + j.val) = D.rankJoint u (D.z u j) ∧
      (D.z u j).val = if j.val ≤ D.stemWidth u + 2 then j.val else 2*D.stemWidth u+3-j.val) ∧
    D.localToJoint u (D.localClass u 0) = D.joint 0 ∧
    D.joint (D.offset u.val + (2 * D.stemWidth u + 3)) = D.joint 0 ∧
    D.rankJoint u 0 = D.joint 0 ∧
    D.rankJoint u ⟨D.stemWidth u,by omega⟩ = D.orbitCorner (D.orbit (D.onRim u 0)) ∧
    (D.stemWidth u = 0 → D.orbitCorner (D.orbit (D.onRim u 0)) = D.joint 0) ∧
    (∀ i : Fin 3,
      D.localToJoint u (D.localTriangle u i) = D.orbitCorner (D.orbit (D.onRim u i)) ∧
      D.localToJoint u (D.localTriangle u (following i)) =
        D.orbitCorner (D.orbit (D.sigma (D.onRim u i)))) ∧
    (∀ t : D.Along u,
      D.bankMate (D.frontPos u t) = some (D.rearPos u t) ∧
      D.joint (D.frontPos u t).val = D.joint ((D.rearPos u t).val+1) ∧
      D.joint ((D.frontPos u t).val+1) = D.joint (D.rearPos u t).val ∧
      (t.val = 0 → D.localNext u (D.localRear u t) = 0 ∧
        (D.rearPos u t).val+1 = D.offset (u.val+1) ∧
        D.joint ((D.rearPos u t).val+1) = D.joint 0)) := by
  refine ⟨D.local_joint_sound u,fun j => ⟨D.localToJoint_class u j,(D.localToJoint_ends u j).2,
    D.local_joint_normal u j⟩,D.localToJoint_root u,(D.block_joint_ends u).2,
    D.rankJoint_zero u,D.rankJoint_width u,D.rankJoint_zero_width u,
    fun i => ⟨D.localToJoint_rim u i,D.localToJoint_rim_tip u i⟩,?_⟩
  intro t
  have hm := (D.local_bank_ranks u t).2.2.1
  refine ⟨hm,(D.joint_stem hm).1,(D.joint_stem hm).2,fun h => ?_⟩
  have e := D.bank_joint_wrap u t h
  exact ⟨e.1,e.2.1,e.2.2.2⟩

theorem exterior_joint_readback :
    (∀ i : Fin D.perimeter.length,
      D.onExterior i = .inr i.rev ∧
      (D.site (D.onExterior i)).val = D.offset D.faces.length + i.val ∧
      D.port (D.site (D.onExterior i)) = mate (D.boundary.get (D.borderIndex i.rev)) ∧
      D.joint (D.offset D.faces.length + i.val) = D.orbitCorner (D.orbit (D.onExterior i)) ∧
      D.joint (D.offset D.faces.length + i.val + 1) =
        D.orbitCorner (D.orbit (D.onExterior (cyclicNext i)))) ∧
    D.joint (D.offset D.faces.length) = D.joint 0 ∧
    D.joint (D.offset D.faces.length + D.perimeter.length) = D.joint 0 ∧
    (D.perimeter.length = 0 → IsEmpty (Fin D.perimeter.length) ∧
      D.offset D.faces.length = D.ports.length ∧ ∀ a : D.Address, ∃ u i, a = D.onRim u i) := by
  refine ⟨fun i => ?_,D.joint_exterior_ends.1,D.joint_exterior_ends.2,fun h => ?_⟩
  · have he := D.joint_exterior_site i
    exact ⟨he.1,he.2.1,he.2.2,D.joint_exterior_read i⟩
  have he := D.joint_exterior_empty h
  exact ⟨he.1,he.2.1,he.2.2.2⟩

/-- Surjective cover only. Interior ranks exhibit both of their literal
renderings, and the empty contour retains just the original joint. -/
theorem joint_representatives :
    Finite D.JointRep ∧ Function.Surjective D.readJoint ∧
    (∀ y : D.Joint,
      (∃ a : D.Address, y = D.orbitCorner (D.orbit a)) ∨
      y = D.joint 0 ∨
      (∃ u : D.Face, ∃ t : Fin (D.stemWidth u), 0 < t.val ∧ t.val < D.stemWidth u ∧
        y = D.localToJoint u (D.localClass u (D.localFront u t)) ∧
        y = D.joint (D.frontPos u t).val ∧
        y = D.joint (D.offset u.val+t.val) ∧
        ∃ b : D.Along u, b.val+1 = t.val ∧
          (D.rearPos u b).val = D.offset u.val + (2*D.stemWidth u + 3 - t.val) ∧
          y = D.joint (D.rearPos u b).val)) ∧
    (D.ports = [] → IsEmpty D.Occ ∧ IsEmpty D.Face ∧ IsEmpty (Fin D.perimeter.length) ∧
      IsEmpty D.RhoOrbit ∧ ∀ y : D.Joint, y = D.joint 0) := by
  refine ⟨D.joint_rep_finite,D.readJoint_surjective,?_,D.joint_empty_ports⟩
  intro y
  rcases D.joint_cover y with h|h|⟨u,t,hp,hl,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr ⟨u,t,hp,hl,rfl,D.interior_joint_read u t hp⟩)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
