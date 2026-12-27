import IU1077LocalLabels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

theorem local_root_rank : (D.localEquiv u (D.localClass u 0)).val = 0 := by
  rw [D.local_equiv_class,D.local_z_value]
  exact ite_eq_left (Nat.zero_le _)

/-- Both orientations of this same original edge survive the local
identifications, with distinct endpoints in the local quotient. -/
theorem local_stem_edge (t : D.Along u) :
    D.localClass u (D.localFront u t) =
      D.localClass u (D.localNext u (D.localRear u t)) ∧
    D.localClass u (D.localNext u (D.localFront u t)) =
      D.localClass u (D.localRear u t) ∧
    (D.localEquiv u (D.localClass u (D.localFront u t))).val = t.val ∧
    (D.localEquiv u (D.localClass u (D.localNext u (D.localFront u t)))).val = t.val+1 ∧
    D.localClass u (D.localFront u t) ≠
      D.localClass u (D.localNext u (D.localFront u t)) := by
  have h := D.local_z_front u t
  refine ⟨Quot.sound (LocalJoin.tail t),Quot.sound (LocalJoin.tip t),h.1,h.2,?_⟩
  intro e
  have bad := congrArg Fin.val ((D.local_class_iff u _ _).mp e)
  rw [h.1,h.2] at bad
  omega

theorem local_stem_size : (D.tile u).face.stem.length = D.stemWidth u := by
  rw [← (D.tile u).front_label,labels,List.length_map]
  rfl

def faceStemDart (t : D.Along u) : Dart f :=
  (D.tile u).face.stem.get ⟨t.val,by rw [D.local_stem_size]; exact t.isLt⟩

theorem local_stem_dart (t : D.Along u) :
    D.localDart u (D.localFront u t) = D.faceStemDart u t := by
  rw [(D.local_stem_darts u t).1]
  have e : (D.tile u).face.stem[t.val]? = some (D.frontPort u t).dart := by
    rw [← (D.tile u).front_label,labels,List.getElem?_map,List.getElem?_eq_getElem t.isLt]
    rfl
  exact (List.getElem?_eq_some_iff.mp e).choose_spec.symm

theorem local_stem_labels (t : D.Along u) :
    D.localNode u (D.localClass u (D.localFront u t)) = source f (D.faceStemDart u t) ∧
    D.localNode u (D.localClass u (D.localNext u (D.localFront u t))) =
      target f (D.faceStemDart u t) := by
  rw [← D.local_stem_dart]
  exact D.local_endpoints u _

def localTriangle (i : Fin 3) := D.localClass u (D.localRim u i)

theorem local_triangle_rank (i : Fin 3) :
    (D.localEquiv u (D.localTriangle u i)).val = D.stemWidth u + i.val :=
  (D.local_z_rim u i).1

theorem local_triangle_edge (i : Fin 3) :
    D.localClass u (D.localNext u (D.localRim u i)) = D.localTriangle u (following i) := by
  apply (D.localEquiv u).injective
  apply Fin.ext
  exact (D.local_z_rim u i).2.trans (D.local_triangle_rank u (following i)).symm

theorem local_triangle_distinct : Function.Injective (D.localTriangle u) := by
  intro i j e
  have h := congrArg (fun q => (D.localEquiv u q).val) e
  change (D.localEquiv u (D.localTriangle u i)).val =
    (D.localEquiv u (D.localTriangle u j)).val at h
  rw [D.local_triangle_rank,D.local_triangle_rank] at h
  exact Fin.ext (Nat.add_left_cancel h)

theorem local_zero_layout (h : D.stemWidth u = 0) :
    IsEmpty (D.Along u) ∧ ∀ j : D.LocalCorner u, ∃ i, j = D.localRim u i := by
  have ht : IsEmpty (D.Along u) := ⟨fun t => Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt) h⟩
  refine ⟨ht,fun j => ?_⟩
  rcases D.local_layout u j with ⟨t,_⟩|e|⟨t,_⟩
  · exact (ht.false t).elim
  · exact e
  exact (ht.false t).elim

theorem local_zero_triangle (h : D.stemWidth u = 0) :
    Function.Bijective (D.localTriangle u) ∧
    D.localClass u 0 = D.localTriangle u 0 ∧
    (∀ i j, ¬ D.LocalJoin u i j) := by
  have e := D.local_zero_layout u h
  refine ⟨⟨D.local_triangle_distinct u,?_⟩,?_,?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ j =>
      obtain ⟨i,rfl⟩ := e.2 j
      exact ⟨i,rfl⟩
  · apply (D.localEquiv u).injective
    apply Fin.ext
    rw [D.local_root_rank,D.local_triangle_rank,h]
    rfl
  intro i j edge
  cases edge with
  | tail t => exact e.1.false t
  | tip t => exact e.1.false t

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
