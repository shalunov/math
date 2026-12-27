import IU1077LocalPositions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

theorem local_rear_index (t : D.Along u) :
    (D.localRear u t).val = 2 * D.stemWidth u + 2 - t.val ∧
    (D.rearPos u t).val = D.offset u.val + (2 * D.stemWidth u + 2 - t.val) := by
  rw [← D.local_rear_pos,D.local_val]
  exact ⟨rfl,rfl⟩

theorem local_is_rear (j : D.LocalCorner u) :
    D.stemWidth u + 2 < j.val ↔ ∃! t, j = D.localRear u t := by
  have hj : j.val < 2 * D.stemWidth u + 3 := j.isLt
  constructor
  · intro h
    let t : D.Along u := ⟨2 * D.stemWidth u + 2 - j.val, by omega⟩
    refine ⟨t,?_,?_⟩
    · apply Fin.ext
      simp only [localRear,t]
      omega
    intro s hs
    have hs' := congrArg Fin.val hs
    simp only [localRear] at hs'
    apply Fin.ext
    have hm : s.val < D.stemWidth u := s.isLt
    dsimp only [t]
    omega
  rintro ⟨t,rfl,_⟩
  have ht : t.val < D.stemWidth u := t.isLt
  simp only [localRear]
  omega

theorem local_layout (j : D.LocalCorner u) :
    (∃ t, j = D.localFront u t) ∨ (∃ i, j = D.localRim u i) ∨ (∃ t, j = D.localRear u t) := by
  by_cases h : j.val < D.stemWidth u
  · exact .inl ⟨⟨j.val,h⟩,rfl⟩
  by_cases hr : j.val ≤ D.stemWidth u + 2
  · refine .inr (.inl ⟨⟨j.val - D.stemWidth u,by omega⟩,?_⟩)
    exact Fin.ext (Nat.add_sub_of_le (le_of_not_gt h)).symm
  exact .inr (.inr (((D.local_is_rear u j).mp (lt_of_not_ge hr)).exists))

theorem local_mates (t : D.Along u) :
    D.bankMate (D.localOcc u (D.localFront u t)) = some (D.localOcc u (D.localRear u t)) ∧
    D.bankMate (D.localOcc u (D.localRear u t)) = some (D.localOcc u (D.localFront u t)) := by
  rw [D.local_front_pos,D.local_rear_pos]
  have h : D.bankMate (D.frontPos u t) = some (D.rearPos u t) :=
    (D.bank_some _ _).mpr ⟨u,t,.inl ⟨rfl,rfl⟩⟩
  exact ⟨h,(D.bank_partial _ _ h).2⟩

theorem local_rim_free (i : Fin 3) :
    D.bankMate (D.localOcc u (D.localRim u i)) = none := by
  rw [D.local_rim_pos]
  exact (D.bank_none _).mpr ((D.free_iff_site _).mp (D.site_free (.inl (u,i))))

/-- Even the target here ranges over all original absolute occurrences. -/
theorem local_bank_exact (j : D.LocalCorner u) (k : D.Occ) :
    D.bankMate (D.localOcc u j) = some k ↔
    ∃ t : D.Along u,
      (j = D.localFront u t ∧ k = D.localOcc u (D.localRear u t)) ∨
      (j = D.localRear u t ∧ k = D.localOcc u (D.localFront u t)) := by
  constructor
  · intro h
    rcases D.local_layout u j with ⟨t,rfl⟩|⟨i,rfl⟩|⟨t,rfl⟩
    · exact ⟨t,.inl ⟨rfl,Option.some.inj (h.symm.trans (D.local_mates u t).1)⟩⟩
    · rw [D.local_rim_free] at h
      contradiction
    exact ⟨t,.inr ⟨rfl,Option.some.inj (h.symm.trans (D.local_mates u t).2)⟩⟩
  rintro ⟨t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (D.local_mates u t).1
  exact (D.local_mates u t).2

theorem local_mate_unique (j : D.LocalCorner u) (k : D.Occ)
    (e : D.bankMate (D.localOcc u j) = some k) :
    ∃! i : D.LocalCorner u, D.localOcc u i = k := by
  obtain ⟨t,⟨_,rfl⟩|⟨_,rfl⟩⟩ := (D.local_bank_exact u j k).mp e
  · exact ⟨_,rfl,fun _ h => D.local_injective u h⟩
  exact ⟨_,rfl,fun _ h => D.local_injective u h⟩

theorem local_stem_ports (t : D.Along u) :
    D.localPort u (D.localFront u t) = D.frontPort u t ∧
    D.localPort u (D.localRear u t) = mate (D.rearPort u t) ∧
    D.reading (D.localOcc u (D.localRear u t)) =
      D.reverseArrow (D.reading (D.localOcc u (D.localFront u t))) := by
  refine ⟨?_,?_,((D.bank_some _ _).mp (D.local_mates u t).1).reverses⟩
  · rw [← D.local_read,D.local_front_pos,D.front_read]
  rw [← D.local_read,D.local_rear_pos,D.rear_read]

theorem local_rim_port (i : Fin 3) :
    D.localPort u (D.localRim u i) = (D.tile u).edge i ∧
    D.reading (D.localOcc u (D.localRim u i)) = D.atSide (.inl (u,i)) := by
  rw [← D.local_read,D.local_rim_pos]
  exact ⟨D.rim_read u i,D.site_read (.inl (u,i))⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
