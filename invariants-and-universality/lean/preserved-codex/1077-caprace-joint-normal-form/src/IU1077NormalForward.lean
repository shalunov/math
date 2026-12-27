import IU1077NormalCorners
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Evaluation of the disjoint representatives in the existing quotient. -/
def normalRead : D.NormalCorner → D.Joint
  | .inl ⟨u,q⟩ => D.localToJoint u q
  | .inr (.inl k) => D.orbitCorner (D.orbit (D.onExterior k))
  | .inr (.inr _) => D.joint 0

theorem normalRead_face (u : D.Face) (j : D.LocalCorner u) :
    D.normalRead (D.faceTag u j) = D.joint (D.offset u.val+j.val) :=
  D.localToJoint_class u j

theorem normalRead_exterior (k : Fin D.perimeter.length) :
    D.normalRead (D.exteriorTag k) = D.joint (D.offset D.faces.length+k.val) :=
  (D.joint_exterior_read k).1.symm

theorem normalRead_root : D.normalRead D.rootTag = D.joint 0 := rfl

theorem normalRead_ends (i : D.Occ) :
    D.normalRead (D.normalBefore i) = D.joint i.val ∧
    D.normalRead (D.normalAfter i) = D.joint (i.val+1) := by
  obtain ⟨⟨u,j⟩|k,rfl⟩ := D.blockOcc_surjective i
  · rw [blockOcc,(D.normal_face u j).1,(D.normal_face u j).2]
    exact D.localToJoint_ends u j
  rw [blockOcc,(D.normal_exterior k).1,(D.normal_exterior k).2,(D.joint_exterior_site k).2.1]
  exact ⟨(D.joint_exterior_read k).1.symm,(D.joint_exterior_read k).2.symm⟩

theorem normalRead_seam {i j : D.Occ} (h : D.Stroke .raw i j) :
    D.normalRead (D.normalBefore i) = D.normalRead (D.normalAfter j) ∧
    D.normalRead (D.normalAfter i) = D.normalRead (D.normalBefore j) := by
  have he : D.port j = mate (D.port i) := h
  have ha := D.occ_at j
  rw [he] at ha
  rw [(D.normalRead_ends i).1,(D.normalRead_ends j).2,(D.normalRead_ends i).2,
    (D.normalRead_ends j).1]
  exact D.joint_raw (D.occ_at i) ha

theorem normalRead_sound (v w : D.NormalCorner) (h : D.NormalJoin v w) :
    D.normalRead v = D.normalRead w := by
  cases h with
  | face u => exact (D.localToJoint_root u).symm
  | exterior hp =>
    rw [D.normalRead_exterior,D.normalRead_root]
    exact (D.joint_offset le_rfl).symm
  | seam _ _ e => exact (D.normalRead_seam e).1

def normalToJoint : D.NormalQuot → D.Joint :=
  Quot.lift D.normalRead D.normalRead_sound

theorem normalToJoint_class (v : D.NormalCorner) :
    D.normalToJoint (D.normalClass v) = D.normalRead v := rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
