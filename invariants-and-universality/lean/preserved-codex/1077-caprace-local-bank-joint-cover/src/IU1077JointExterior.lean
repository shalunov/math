import IU1077JointRanks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A forward perimeter index has the mate of its boundary port at
the reversed position in the final block. -/
theorem joint_border_site (k : Fin D.perimeter.length) :
    (D.site (.inr k)).val = D.offset D.faces.length + k.rev.val ∧
    D.port (D.site (.inr k)) = mate (D.boundary.get (D.borderIndex k)) := by
  refine ⟨?_,D.border_read k⟩
  rw [site,D.border_val,← D.full_offset,← D.border_size,Fin.val_rev]
  omega

theorem joint_exterior_site (i : Fin D.perimeter.length) :
    D.onExterior i = .inr i.rev ∧
    (D.site (D.onExterior i)).val = D.offset D.faces.length + i.val ∧
    D.port (D.site (D.onExterior i)) = mate (D.boundary.get (D.borderIndex i.rev)) := by
  have he := D.joint_border_site i.rev
  rw [Fin.rev_rev] at he
  exact ⟨rfl,he⟩

/-- In the forward numbering of the boundary, the before and after
corners appear in the opposite order in the exterior. -/
theorem joint_border_read (k : Fin D.perimeter.length) :
    let a : D.Address := .inr k
    let b := D.boundary.get (D.borderIndex k)
    D.orbitCorner (D.orbit a) = D.joint (D.offset D.faces.length + k.rev.val) ∧
    D.orbitCorner (D.orbit (D.sigma a)) = D.joint (D.offset D.faces.length + k.rev.val + 1) ∧
    D.encode (some (mate b)) = D.orbitCorner (D.orbit a) ∧
    D.encode (some b) = D.orbitCorner (D.orbit (D.sigma a)) := by
  dsimp only
  have he := D.orbit_corner (.inr k)
  rw [(D.joint_border_site k).1] at he
  refine ⟨he.1,he.2.2,?_⟩
  have hb : Raw.At D.boundary k.val (D.boundary.get (D.borderIndex k)) :=
    List.getElem?_eq_getElem (D.borderIndex k).isLt
  obtain ⟨h1,h2⟩ := D.exterior_sequence.endpoints hb
  rw [he.1,he.2.2,h1,h2,Fin.val_rev,← D.border_size]
  exact ⟨rfl,congrArg D.joint (by have := k.isLt; omega)⟩

theorem joint_exterior_read (i : Fin D.perimeter.length) :
    D.joint (D.offset D.faces.length + i.val) = D.orbitCorner (D.orbit (D.onExterior i)) ∧
    D.joint (D.offset D.faces.length + i.val + 1) =
      D.orbitCorner (D.orbit (D.onExterior (cyclicNext i))) := by
  have he := D.orbit_corner (D.onExterior i)
  rw [(D.joint_exterior_site i).2.1,D.onExterior_step] at he
  exact ⟨he.1.symm,he.2.2.symm⟩

theorem joint_exterior_ends :
    D.joint (D.offset D.faces.length) = D.joint 0 ∧
    D.joint (D.offset D.faces.length + D.perimeter.length) = D.joint 0 := by
  refine ⟨D.joint_offset le_rfl,?_⟩
  rw [D.border_size,← D.ports_length,D.joint_wrap]

theorem joint_exterior_wrap (h : 0 < D.perimeter.length) :
    let first : Fin D.perimeter.length := ⟨0,h⟩
    let last : Fin D.perimeter.length := ⟨D.perimeter.length-1,by omega⟩
    D.onExterior first = .inr last ∧ D.onExterior last = .inr first ∧
    D.sigma (D.onExterior last) = D.onExterior first ∧
    D.orbitCorner (D.orbit (D.onExterior first)) = D.joint 0 ∧
    D.joint ((D.site (D.onExterior last)).val+1) = D.joint 0 := by
  intro first last
  have hf : D.onExterior first = .inr last := rfl
  have hl : D.onExterior last = .inr first := by
    apply congrArg Sum.inr
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp only [first,last]
    omega
  refine ⟨hf,hl,?_,?_,?_⟩
  · rw [hl,hf]
    exact D.exterior_wrap h
  · rw [← (D.joint_exterior_read first).1]
    exact D.joint_exterior_ends.1
  rw [(D.joint_exterior_site last).2.1]
  have eq : D.offset D.faces.length + last.val + 1 =
      D.offset D.faces.length + D.perimeter.length := by dsimp only [last]; omega
  rw [eq]
  exact D.joint_exterior_ends.2

theorem joint_exterior_singleton (h : D.perimeter.length = 1) (k : Fin D.perimeter.length) :
    D.sigma (.inr k) = .inr k ∧
    D.orbitCorner (D.orbit (.inr k)) = D.joint 0 ∧
    D.joint ((D.site (.inr k)).val+1) = D.joint 0 := by
  have hs := D.exterior_singleton h k
  have hk : k.rev.val = 0 := by rw [Fin.val_rev]; omega
  have he := (D.joint_border_read k).1
  rw [hk,Nat.add_zero,D.joint_exterior_ends.1] at he
  refine ⟨hs,he,?_⟩
  rw [← (D.orbit_corner (.inr k)).2.2,hs,he]

theorem joint_exterior_empty (h : D.perimeter.length = 0) :
    IsEmpty (Fin D.perimeter.length) ∧ D.offset D.faces.length = D.ports.length ∧
    D.joint (D.offset D.faces.length) = D.joint 0 ∧
    (∀ a : D.Address, ∃ u i, a = D.onRim u i) := by
  refine ⟨(D.empty_exterior h).1,?_,D.joint_exterior_ends.1,(D.empty_exterior h).2⟩
  rw [D.ports_length,← D.border_size,h,Nat.add_zero]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
