import IU1077NormalStarts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- In a block interior the tags already agree. At the wrap, record the
exact next offset and the two initial corners before using any seam. -/
theorem cutTag_face_step (u : D.Face) (j : D.LocalCorner u) :
    let i := D.localOcc u j
    (j.val+1 < 2 * D.stemWidth u+3 ∧ D.normalAfter i = D.cutTag (i.val+1)) ∨
    (j.val+1 = 2 * D.stemWidth u+3 ∧ i.val+1 = D.offset (u.val+1) ∧
      D.normalAfter i = D.faceTag u 0 ∧ D.IsBlockStart (D.cutTag (i.val+1))) := by
  dsimp only
  rw [(D.normal_face u j).2,D.local_val]
  by_cases h : j.val+1 < 2 * D.stemWidth u+3
  · refine .inl ⟨h,?_⟩
    rw [← D.cutTag_face u (D.localNext u j),D.local_next_val,ite_eq_left h,Nat.add_assoc]
  have he : j.val+1 = 2 * D.stemWidth u+3 := by omega
  have hi : D.offset u.val+j.val+1 = D.offset (u.val+1) := by
    rw [D.offset_next,D.local_size,Nat.add_assoc,he]
  exact .inr ⟨he,hi,congrArg (D.faceTag u) (D.local_wrap u j he).1,
    hi.symm ▸ D.cutTag_offset u.isLt⟩

theorem cutTag_exterior_step (k : Fin D.perimeter.length) :
    let i := D.site (D.onExterior k)
    (k.val+1 < D.perimeter.length ∧ D.normalAfter i = D.cutTag (i.val+1)) ∨
    (k.val+1 = D.perimeter.length ∧ i.val+1 = D.ports.length ∧
      D.normalAfter i = D.exteriorTag ⟨0,Nat.zero_lt_of_lt k.isLt⟩ ∧
      D.cutTag (i.val+1) = D.rootTag) := by
  dsimp only
  rw [(D.normal_exterior k).2,(D.joint_exterior_site k).2.1]
  by_cases h : k.val+1 < D.perimeter.length
  · refine .inl ⟨h,?_⟩
    rw [← D.cutTag_exterior (cyclicNext k),Nat.add_assoc]
    simp only [cyclicNext,ite_eq_left h]
  have he : k.val+1 = D.perimeter.length := by omega
  have hi : D.offset D.faces.length + k.val + 1 = D.ports.length := by
    rw [D.ports_length,Nat.add_assoc,he,D.border_size]
  refine .inr ⟨he,hi,congrArg D.exteriorTag (Fin.ext (ite_eq_right h)),?_⟩
  rw [hi,D.cutTag_end]

/-- The local successor is the next global cut up to starts alone. -/
theorem cutTag_step (i : D.Occ) :
    D.normalAfter i = D.cutTag (i.val+1) ∨
    (D.IsBlockStart (D.normalAfter i) ∧ D.IsBlockStart (D.cutTag (i.val+1))) := by
  obtain ⟨⟨u,j⟩|k,rfl⟩ := D.blockOcc_surjective i
  · rw [blockOcc]
    rcases D.cutTag_face_step u j with ⟨_,e⟩|⟨_,_,e,h⟩
    · exact .inl e
    rw [e]
    exact .inr ⟨.face u,h⟩
  rw [blockOcc]
  rcases D.cutTag_exterior_step k with ⟨_,e⟩|⟨_,_,e,h⟩
  · exact .inl e
  rw [e,h]
  exact .inr ⟨.exterior _,.root⟩

theorem normalCut_ends (i : D.Occ) :
    D.normalCut i.val = D.normalClass (D.normalBefore i) ∧
    D.normalCut (i.val+1) = D.normalClass (D.normalAfter i) := by
  refine ⟨congrArg D.normalClass (D.cutTag_occ i),?_⟩
  rcases D.cutTag_step i with e|⟨h,k⟩
  · exact congrArg D.normalClass e.symm
  exact (D.normalClass_start k).trans (D.normalClass_start h).symm

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
