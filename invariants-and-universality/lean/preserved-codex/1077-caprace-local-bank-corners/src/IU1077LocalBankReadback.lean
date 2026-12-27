import IU1077LocalEdges
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

/-- Read both orientations on the same indexed bank chord. -/
theorem local_bank_ranks (t : D.Along u) :
    D.localOcc u (D.localFront u t) = D.frontPos u t ∧
    D.localOcc u (D.localRear u t) = D.rearPos u t ∧
    D.bankMate (D.frontPos u t) = some (D.rearPos u t) ∧
    D.bankMate (D.rearPos u t) = some (D.frontPos u t) ∧
    (D.rearPos u t).val = D.offset u.val + (2 * D.stemWidth u + 2 - t.val) ∧
    (D.z u (D.localFront u t)).val = t.val ∧
    (D.z u (D.localNext u (D.localFront u t))).val = t.val+1 ∧
    (D.z u (D.localRear u t)).val = t.val+1 ∧
    (D.z u (D.localNext u (D.localRear u t))).val = t.val := by
  have h := D.local_mates u t
  rw [D.local_front_pos,D.local_rear_pos] at h
  exact ⟨D.local_front_pos u t,D.local_rear_pos u t,h.1,h.2,
    (D.local_rear_index u t).2,(D.local_z_front u t).1,
    (D.local_z_front u t).2,D.local_z_rear u t⟩

/-- A single block before any further identifications. Its quotient
uses only LocalJoin, characterized by local_join_iff on actual positions. -/
theorem local_bank_readback :
    (D.tile u).contour.length = 2 * D.stemWidth u + 3 ∧
    (∀ j : D.LocalCorner u,
      (D.localOcc u j).val = D.offset u.val + j.val ∧
      D.port (D.localOcc u j) = D.localPort u j ∧
      (D.localEquiv u (D.localClass u j)).val =
        if j.val ≤ D.stemWidth u + 2 then j.val else 2 * D.stemWidth u + 3 - j.val) ∧
    (∀ i j, Relation.EqvGen (D.LocalJoin u) i j ↔ D.z u i = D.z u j) ∧
    (∀ j : D.LocalCorner u, ∃! k : D.LocalCorner u, k.val ≤ D.stemWidth u + 2 ∧
      Relation.EqvGen (D.LocalJoin u) j k) ∧
    (∀ q : D.LocalVertex u, (D.localEquiv u).symm (D.localEquiv u q) = q) ∧
    (∀ k : Fin (D.stemWidth u + 3), D.localEquiv u ((D.localEquiv u).symm k) = k) ∧
    (D.localEquiv u (D.localClass u 0)).val = 0 ∧
    D.localNode u (D.localClass u 0) = x ∧
    (∀ t : D.Along u,
      D.localClass u (D.localFront u t) =
        D.localClass u (D.localNext u (D.localRear u t)) ∧
      D.localClass u (D.localNext u (D.localFront u t)) =
        D.localClass u (D.localRear u t) ∧
      (D.localEquiv u (D.localClass u (D.localFront u t))).val = t.val ∧
      (D.localEquiv u (D.localClass u (D.localNext u (D.localFront u t)))).val = t.val+1 ∧
      D.localClass u (D.localFront u t) ≠
        D.localClass u (D.localNext u (D.localFront u t))) ∧
    Function.Injective (D.localTriangle u) ∧
    (∀ i : Fin 3,
      D.localOcc u (D.localRim u i) = D.rimPos u i ∧
      (D.localEquiv u (D.localTriangle u i)).val = D.stemWidth u + i.val ∧
      D.localClass u (D.localNext u (D.localRim u i)) = D.localTriangle u (following i) ∧
      D.localNode u (D.localTriangle u i) = (D.tile u).face.corner i) ∧
    (D.stemWidth u = 0 → Function.Bijective (D.localTriangle u) ∧
      D.localClass u 0 = D.localTriangle u 0 ∧ ∀ i j, ¬ D.LocalJoin u i j) :=
  ⟨D.local_size u,fun j => ⟨D.local_val u j,D.local_read u j,D.local_z_value u j⟩,
   D.local_relation_iff u,D.local_unique u,(D.localEquiv u).symm_apply_apply,
   (D.localEquiv u).apply_symm_apply,D.local_root_rank u,D.local_root_label u,
   D.local_stem_edge u,D.local_triangle_distinct u,
   fun i => ⟨D.local_rim_pos u i,D.local_triangle_rank u i,D.local_triangle_edge u i,
     (D.local_triangle_labels u i).1⟩,D.local_zero_triangle u⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
