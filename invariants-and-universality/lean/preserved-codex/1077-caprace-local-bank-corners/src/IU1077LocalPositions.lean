import IU1077RotationReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

/-- The corner before a port of this one contour. -/
abbrev LocalCorner := Fin (2 * D.stemWidth u + 3)

theorem local_size : (D.tile u).contour.length = 2 * D.stemWidth u + 3 := by
  rw [D.block_size]
  omega

/-- Take the successor in this face only, including its own last-to-first turn. -/
def localNext (j : D.LocalCorner u) : D.LocalCorner u := cyclicNext j

def localFront (t : D.Along u) : D.LocalCorner u :=
  ⟨t.val,by have := t.isLt; omega⟩

def localRim (i : Fin 3) : D.LocalCorner u :=
  ⟨D.stemWidth u + i.val,by omega⟩

def localRear (t : D.Along u) : D.LocalCorner u :=
  ⟨2 * D.stemWidth u + 2 - t.val,by omega⟩

def localPort (j : D.LocalCorner u) : Port f :=
  (D.tile u).contour.get ⟨j.val,by rw [D.local_size]; exact j.isLt⟩

theorem local_at (j : D.LocalCorner u) :
    Raw.At D.ports (D.offset u.val + j.val) (D.localPort u j) := by
  apply D.in_block
  exact List.getElem?_eq_getElem (by rw [D.local_size]; exact j.isLt)

def localOcc (j : D.LocalCorner u) : D.Occ := D.atOccurrence (D.local_at u j)

theorem local_read (j : D.LocalCorner u) :
    D.port (D.localOcc u j) = D.localPort u j := D.read_occurrence _

theorem local_val (j : D.LocalCorner u) :
    (D.localOcc u j).val = D.offset u.val + j.val := rfl

theorem local_injective : Function.Injective (D.localOcc u) := by
  intro i j he
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val he : D.offset u.val + i.val = D.offset u.val + j.val)

theorem local_bounds (j : D.LocalCorner u) :
    D.offset u.val ≤ (D.localOcc u j).val ∧
    (D.localOcc u j).val < D.offset (u.val+1) := by
  rw [D.local_val,D.offset_next,D.local_size]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩

theorem local_range (i : D.Occ) : (∃! j, D.localOcc u j = i) ↔
    D.offset u.val ≤ i.val ∧ i.val < D.offset (u.val+1) := by
  constructor
  · rintro ⟨j,rfl,_⟩
    exact D.local_bounds u j
  rintro ⟨hl,hr⟩
  rw [D.offset_next,D.local_size] at hr
  let j : D.LocalCorner u := ⟨i.val - D.offset u.val,by omega⟩
  have h : D.localOcc u j = i := by
    apply Fin.ext
    rw [D.local_val]
    exact Nat.add_sub_of_le hl
  exact ⟨j,h,fun _ e => D.local_injective u (e.trans h.symm)⟩

theorem local_before {v : D.Face} (h : u < v) (j : D.LocalCorner u) (k : D.LocalCorner v) :
    D.localOcc u j < D.localOcc v k := by
  exact ((D.local_bounds u j).2.trans_le (D.offset_mono h)).trans_le (D.local_bounds v k).1

theorem local_disjoint {v : D.Face} (h : u ≠ v) (j : D.LocalCorner u) (k : D.LocalCorner v) :
    D.localOcc u j ≠ D.localOcc v k := by
  rcases lt_or_gt_of_ne h with e|e
  · exact (D.local_before u e j k).ne
  exact (D.local_before v e k j).ne.symm

theorem local_before_border (j : D.LocalCorner u) (k : Fin D.perimeter.length) :
    D.localOcc u j < D.borderPos k := by
  have h := (D.local_bounds u j).2.trans_le (D.offset_mono (show u.val+1 ≤ D.faces.length from u.isLt))
  rw [D.full_offset] at h
  rw [Fin.lt_def,D.border_val]
  exact h.trans_le (Nat.le_add_right ..)

theorem local_front_pos (t : D.Along u) : D.localOcc u (D.localFront u t) = D.frontPos u t := by
  apply Fin.ext
  rw [D.local_val,D.front_val]
  rfl

theorem local_rear_pos (t : D.Along u) : D.localOcc u (D.localRear u t) = D.rearPos u t := by
  have ht : t.val < D.stemWidth u := t.isLt
  apply Fin.ext
  rw [D.local_val,D.rear_val]
  simp only [localRear]
  omega

theorem local_rim_pos (i : Fin 3) : D.localOcc u (D.localRim u i) = D.rimPos u i := by
  apply Fin.ext
  rw [D.local_val,D.rim_val]
  rfl

theorem local_wrap (j : D.LocalCorner u) (h : j.val+1 = 2 * D.stemWidth u+3) :
    D.localNext u j = 0 ∧ (D.localOcc u (D.localNext u j)).val = D.offset u.val := by
  have e : D.localNext u j = 0 := by
    apply Fin.ext
    exact ite_eq_right (Nat.not_lt_of_ge h.ge)
  rw [e,D.local_val]
  exact ⟨rfl,rfl⟩

theorem local_rear_wrap (t : D.Along u) (ht : t.val = 0) :
    D.localNext u (D.localRear u t) = 0 ∧
    (D.localOcc u (D.localNext u (D.localRear u t))).val = D.offset u.val :=
  D.local_wrap u _ (by simp only [localRear,ht,Nat.sub_zero])

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
