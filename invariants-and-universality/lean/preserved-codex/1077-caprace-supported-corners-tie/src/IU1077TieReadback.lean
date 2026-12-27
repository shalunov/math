import IU1077TieEquiv
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem equiv_root : (D.cornerEquiv (D.joint 0)).val = D.root := D.toPoint_root

theorem equiv_wrap : (D.cornerEquiv (D.joint D.ports.length)).val = D.root := by
  rw [D.joint_wrap,D.equiv_root]

theorem equiv_offset (i : ℕ) (hi : i ≤ D.faces.length) :
    (D.cornerEquiv (D.joint (D.offset i))).val = D.root := by
  rw [D.joint_offset hi,D.equiv_root]

theorem equiv_exterior :
    (D.cornerEquiv (D.joint (D.faces.flatMap MarkedFace.contour).length)).val = D.root := by
  rw [← D.full_offset]
  exact D.equiv_offset _ le_rfl

theorem empty_joint (h : D.ports = []) (z : D.Joint) : z = D.joint 0 := by
  obtain ⟨n,hn,rfl⟩ := D.joint_represent z
  rw [h,List.length_nil] at hn
  rw [Nat.eq_zero_of_le_zero hn]

theorem empty_vertices (h : D.ports = []) (y : ↥D.vertices) : y.val = D.root := by
  obtain ⟨z,rfl⟩ := D.cornerEquiv.surjective y
  rw [D.empty_joint h z,D.equiv_root]

theorem equiv_occ (i : D.Occ) :
    (D.cornerEquiv (D.joint i.val)).val = D.point (some (D.port i)) ∧
    (D.cornerEquiv (D.joint i.val)).val = D.tail (D.reading i) ∧
    (D.cornerEquiv (D.joint (i.val+1))).val = D.tip (D.reading i) :=
  ⟨D.toPoint_at (D.occ_at i),D.rawPoint_occ i⟩

theorem equiv_address (a : D.Address) :
    (D.cornerEquiv (D.joint (D.site a).val)).val = D.tail (D.atSide a) ∧
    (D.cornerEquiv (D.joint ((D.site a).val+1))).val = D.tip (D.atSide a) := by
  rw [← D.site_read]
  exact (D.equiv_occ (D.site a)).2

theorem inverse_root : D.cornerEquiv.symm ⟨D.root,Or.inl rfl⟩ = D.joint 0 := rfl

theorem inverse_occ (i : D.Occ) :
    D.fromPoint (D.tail (D.reading i)) = D.joint i.val ∧
    D.fromPoint (D.tip (D.reading i)) = D.joint (i.val+1) := D.fromPoint_occ i

theorem inverse_address (a : D.Address) :
    D.fromPoint (D.tail (D.atSide a)) = D.joint (D.site a).val ∧
    D.fromPoint (D.tip (D.atSide a)) = D.joint ((D.site a).val+1) := by
  rw [← D.site_read]
  exact D.inverse_occ (D.site a)

/-- The original paired address interchanges the two corners in the
new quotient itself, before reading any developed labels. -/
theorem joint_pair (a : D.Address) :
    D.joint (D.site (D.pair a)).val = D.joint ((D.site a).val+1) ∧
    D.joint ((D.site (D.pair a)).val+1) = D.joint (D.site a).val := by
  obtain ⟨ht,hp,_⟩ := D.pair_endpoints a
  rw [← (D.inverse_address (D.pair a)).1,← (D.inverse_address (D.pair a)).2,
    ht,hp,(D.inverse_address a).1,(D.inverse_address a).2]
  exact ⟨rfl,rfl⟩

theorem corner_equality {i j : ℕ} (hi : i ≤ D.ports.length) (hj : j ≤ D.ports.length) :
    Relation.EqvGen D.Splice (Raw.corner D.ports i) (Raw.corner D.ports j) ↔
      Relation.EqvGen D.Tie D.ports[i]? D.ports[j]? := by
  rw [D.splice_iff,D.rawPoint_corner hi,D.rawPoint_corner hj]
  exact ⟨fun e => Quot.eqvGen_exact e,fun h => Quot.eqvGen_sound h⟩

/-- All equations refer to the same explicit equivalence. The subtype
on the original side includes the common root even without any ports. -/
theorem corner_crosswalk :
    (∀ z : D.Joint, D.cornerEquiv.symm (D.cornerEquiv z) = z) ∧
    (∀ y : ↥D.vertices, D.cornerEquiv (D.cornerEquiv.symm y) = y) ∧
    (D.cornerEquiv (D.joint 0)).val = D.root ∧
    (D.cornerEquiv (D.joint D.ports.length)).val = D.root ∧
    (∀ i ≤ D.faces.length, (D.cornerEquiv (D.joint (D.offset i))).val = D.root) ∧
    (D.ports = [] → ∀ y : ↥D.vertices, y.val = D.root) ∧
    (∀ i : D.Occ,
      (D.cornerEquiv (D.joint i.val)).val = D.point (some (D.port i)) ∧
      (D.cornerEquiv (D.joint i.val)).val = D.tail (D.reading i) ∧
      (D.cornerEquiv (D.joint (i.val+1))).val = D.tip (D.reading i)) ∧
    (∀ a : D.Address,
      (D.cornerEquiv (D.joint (D.site a).val)).val = D.tail (D.atSide a) ∧
      (D.cornerEquiv (D.joint ((D.site a).val+1))).val = D.tip (D.atSide a)) ∧
    (∀ v w, Relation.EqvGen D.Splice v w ↔ D.rawPoint v = D.rawPoint w) ∧
    (∀ u v, D.Tie u v → D.Used u ∧ D.Used v) :=
  ⟨D.cornerEquiv.symm_apply_apply,D.cornerEquiv.apply_symm_apply,D.equiv_root,D.equiv_wrap,
    D.equiv_offset,D.empty_vertices,D.equiv_occ,D.equiv_address,D.splice_iff,
    fun _ _ h => h.used⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
