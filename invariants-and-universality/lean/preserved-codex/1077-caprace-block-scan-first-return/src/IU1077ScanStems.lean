import IU1077ScanWrap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

theorem wrap_rear (t : D.Along u) :
    D.scanAt (D.onRim u 2) (D.stemWidth u - t.val) = D.localOcc u (D.localRear u t) := by
  have ht : t.val < D.stemWidth u := t.isLt
  rw [D.wrap_scan u _ (by omega)]
  apply congrArg (D.localOcc u)
  apply Fin.ext
  simp only [wrapSlot,localRear]
  split <;> omega

theorem wrap_front (t : D.Along u) :
    D.scanAt (D.onRim u 2) (D.stemWidth u + 1 + t.val) = D.localOcc u (D.localFront u t) := by
  have ht : t.val < D.stemWidth u := t.isLt
  rw [D.wrap_scan u _ (by omega)]
  apply congrArg (D.localOcc u)
  apply Fin.ext
  simp only [wrapSlot,localFront]
  split <;> omega

/-- As t increases from 0 to w-1 the first run traverses the rear
in reverse, and the second run traverses the front in forward order. -/
theorem wrap_order (t : D.Along u) :
    (D.scanAt (D.onRim u 2) (t.val+1) = D.rearPos u t.rev ∧
      (D.scanAt (D.onRim u 2) (t.val+1)).val = D.offset u.val + (D.stemWidth u+3+t.val)) ∧
    (D.scanAt (D.onRim u 2) (D.stemWidth u+1+t.val) = D.frontPos u t ∧
      (D.scanAt (D.onRim u 2) (D.stemWidth u+1+t.val)).val = D.offset u.val + t.val) := by
  have ht : t.val < D.stemWidth u := t.isLt
  have et : D.stemWidth u - t.rev.val = t.val + 1 := by rw [Fin.val_rev]; omega
  have e := D.wrap_rear u t.rev
  rw [et,D.local_rear_pos] at e
  rw [e,D.wrap_front u t,D.local_front_pos,D.front_val,D.rear_val,Fin.val_rev]
  exact ⟨⟨rfl,by omega⟩,rfl,rfl⟩

/-- The times refer to the same t on the two physical banks.
Reversal is read from the actual rendered rear port. -/
theorem wrap_stem_read (t : D.Along u) :
    let a := D.onRim u 2
    let r := D.scanAt a (D.stemWidth u - t.val)
    let l := D.scanAt a (D.stemWidth u + 1 + t.val)
    r = D.rearPos u t ∧ l = D.frontPos u t ∧ r ≠ l ∧
    D.bankMate r = some l ∧ D.bankMate l = some r ∧
    D.StemOcc r ∧ ¬ D.FreeOcc r ∧ D.StemOcc l ∧ ¬ D.FreeOcc l ∧
    D.port r = mate (D.rearPort u t) ∧ D.port l = D.frontPort u t ∧
    D.reading r = D.reverseArrow (D.reading l) := by
  dsimp only
  rw [D.wrap_rear,D.wrap_front]
  obtain ⟨e,g⟩ := D.local_mates u t
  obtain ⟨fl,rr,rev⟩ := D.local_stem_ports u t
  obtain ⟨sr,nr⟩ := D.scan_nonfree_mate g
  obtain ⟨sl,nl⟩ := D.scan_nonfree_mate e
  exact ⟨D.local_rear_pos u t,D.local_front_pos u t,(D.bank_partial _ _ g).1,
    g,e,sr,nr,sl,nl,(D.local_read u _).trans rr,(D.local_read u _).trans fl,rev⟩

theorem wrap_interior (k : ℕ) (pos : 0 < k) (lt : k < 2 * D.stemWidth u + 1) :
    let i := D.scanAt (D.onRim u 2) k
    D.StemOcc i ∧ ¬ D.FreeOcc i ∧
    ((∃ t : D.Along u, k = t.val+1 ∧ i = D.rearPos u t.rev) ∨
      ∃ t : D.Along u, k = D.stemWidth u+1+t.val ∧ i = D.frontPos u t) := by
  dsimp only
  have nf : ¬ D.FreeOcc (D.scanAt (D.onRim u 2) k) := by
    rw [D.wrap_free_iff u _ lt.le]
    omega
  have st := (D.B_stem _).mp (fun e => nf ((D.B_free _).mp e))
  refine ⟨st,nf,?_⟩
  by_cases h : k ≤ D.stemWidth u
  · let t : D.Along u := ⟨k-1,by omega⟩
    have he : k = t.val + 1 := by dsimp [t]; omega
    exact .inl ⟨t,he,(congrArg (D.scanAt _) he).trans (D.wrap_order u t).1.1⟩
  let t : D.Along u := ⟨k-(D.stemWidth u+1),by omega⟩
  have he : k = D.stemWidth u + 1 + t.val := by dsimp [t]; omega
  exact .inr ⟨t,he,(congrArg (D.scanAt _) he).trans (D.wrap_order u t).2.1⟩

theorem wrap_zero_width (h : D.stemWidth u = 0) :
    IsEmpty (D.Along u) ∧ D.scanTime (D.onRim u 2) = 1 ∧
    D.blockNext (D.site (D.onRim u 2)) = D.site (D.onRim u 0) ∧
    ¬ ∃ k : ℕ, 0 < k ∧ k < D.scanTime (D.onRim u 2) := by
  have exit := D.wrap_finish u
  rw [h] at exit
  have one : D.scanTime (D.onRim u 2) = 1 := by simp [scanTime,onRim,h]
  refine ⟨⟨fun t => ?_⟩,one,exit,?_⟩
  · have ht : t.val < D.stemWidth u := t.isLt
    omega
  rw [one]
  omega

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
