import IU1077ScanPositions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

/-- On the arc from rim 2 to rim 0 the last slot of the block is
visited at time w, then the successor wraps to the local slot zero. -/
def wrapSlot (k : ℕ) (hk : k ≤ 2 * D.stemWidth u + 1) : D.LocalCorner u :=
  ⟨if k ≤ D.stemWidth u then D.stemWidth u + 2 + k else k - (D.stemWidth u + 1),
    by split <;> omega⟩

theorem wrapSlot_first : D.wrapSlot u 0 (Nat.zero_le _) = D.localRim u 2 := by
  apply Fin.ext
  simp [wrapSlot,localRim]

theorem wrapSlot_last :
    D.wrapSlot u (2 * D.stemWidth u + 1) le_rfl = D.localRim u 0 := by
  apply Fin.ext
  simp only [wrapSlot,localRim,Fin.val_zero]
  split <;> omega

theorem wrapSlot_next (k : ℕ) (hk : k < 2 * D.stemWidth u + 1) :
    D.localNext u (D.wrapSlot u k hk.le) = D.wrapSlot u (k+1) hk := by
  apply Fin.ext
  simp only [D.local_next_val,wrapSlot]
  split_ifs <;> omega

theorem wrap_scan (k : ℕ) (hk : k ≤ 2 * D.stemWidth u + 1) :
    D.scanAt (D.onRim u 2) k = D.localOcc u (D.wrapSlot u k hk) := by
  induction k with
  | zero => rw [D.scan_start,D.scan_rim_start,D.wrapSlot_first]
  | succ k ih =>
    rw [D.scan_step,ih (by omega),(D.blockNext_face u _).1,D.wrapSlot_next u k hk]

theorem wrap_offset (k : ℕ) (hk : k ≤ 2 * D.stemWidth u + 1) :
    (D.scanAt (D.onRim u 2) k).val = D.offset u.val +
      (if k ≤ D.stemWidth u then D.stemWidth u + 2 + k else k - (D.stemWidth u + 1)) := by
  rw [D.wrap_scan u k hk,D.local_val]
  rfl

/-- No two physical slots in the entire closed time interval coincide. -/
theorem wrap_injective (k l : ℕ) (hk : k ≤ 2 * D.stemWidth u + 1)
    (hl : l ≤ 2 * D.stemWidth u + 1) :
    D.scanAt (D.onRim u 2) k = D.scanAt (D.onRim u 2) l ↔ k = l := by
  refine ⟨fun h => ?_,fun e => congrArg (D.scanAt _) e⟩
  have eq := congrArg Fin.val h
  rw [D.wrap_offset u k hk,D.wrap_offset u l hl] at eq
  split_ifs at eq <;> omega

theorem wrap_free_iff (k : ℕ) (hk : k ≤ 2 * D.stemWidth u + 1) :
    D.FreeOcc (D.scanAt (D.onRim u 2) k) ↔ k = 0 ∨ k = 2 * D.stemWidth u + 1 := by
  rw [D.wrap_scan u k hk,D.scan_local_free]
  simp only [wrapSlot]
  split_ifs <;> omega

theorem wrap_finish :
    D.scanAt (D.onRim u 2) (2 * D.stemWidth u + 1) = D.site (D.onRim u 0) := by
  rw [D.wrap_scan u _ le_rfl,D.wrapSlot_last,D.scan_rim_start]

theorem scan_rim_zero : D.scanAt (D.onRim u 0) 1 = D.site (D.onRim u 1) := by
  rw [D.scan_step,D.scan_start,D.scan_rim_start,D.scan_rim_start,(D.blockNext_face u _).1]
  apply congrArg (D.localOcc u)
  apply Fin.ext
  simp only [D.local_next_val,localRim]
  split <;> omega

theorem scan_rim_one : D.scanAt (D.onRim u 1) 1 = D.site (D.onRim u 2) := by
  rw [D.scan_step,D.scan_start,D.scan_rim_start,D.scan_rim_start,(D.blockNext_face u _).1]
  apply congrArg (D.localOcc u)
  apply Fin.ext
  simp only [D.local_next_val,localRim]
  split <;> omega

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
