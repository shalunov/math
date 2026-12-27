import IU1077ScanStems
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem scan_finish (a : D.Address) :
    D.scanAt a (D.scanTime a) = D.site (D.sigma a) := by
  rcases a with ⟨u,j⟩|k
  · fin_cases j
    · exact D.scan_rim_zero u
    · exact D.scan_rim_one u
    · exact D.wrap_finish u
  exact (D.blockNext_border k).1

theorem scan_early (a : D.Address) (k : ℕ) (pos : 0 < k) (lt : k < D.scanTime a) :
    D.StemOcc (D.scanAt a k) ∧ ¬ D.FreeOcc (D.scanAt a k) := by
  rcases a with ⟨u,j⟩|i
  · rw [scanTime] at lt
    split at lt
    · rename_i h
      subst j
      obtain ⟨st,nf,_⟩ := D.wrap_interior u k pos lt
      exact ⟨st,nf⟩
    omega
  rw [scanTime] at lt
  omega

/-- Minimality is measured on the actual iterates of blockNext. -/
def FirstBlockReturn (a : D.Address) (m : ℕ) : Prop :=
  0 < m ∧ D.FreeOcc (D.scanAt a m) ∧
  ∀ k : ℕ, 0 < k → k < m → ¬ D.FreeOcc (D.scanAt a k)

theorem scan_minimal (a : D.Address) (m : ℕ) (pos : 0 < m) (free : D.FreeOcc (D.scanAt a m)) :
    D.scanTime a ≤ m := by
  by_contra! lt
  exact (D.scan_early a m pos lt).2 free

theorem scan_first_iff (a : D.Address) (m : ℕ) :
    D.FirstBlockReturn a m ↔ m = D.scanTime a := by
  have free : D.FreeOcc (D.scanAt a (D.scanTime a)) := by
    rw [D.scan_finish]
    exact D.site_free _
  constructor
  · rintro ⟨pos,h,early⟩
    apply Nat.le_antisymm _ (D.scan_minimal a m pos h)
    exact le_of_not_gt (fun lt => early _ (D.scanTime_pos a) lt free)
  rintro rfl
  exact ⟨D.scanTime_pos a,free,fun k p l => (D.scan_early a k p l).2⟩

theorem scan_first_unique (a : D.Address) : ∃! m, D.FirstBlockReturn a m :=
  ⟨_,(D.scan_first_iff a _).mpr rfl,fun _ h => (D.scan_first_iff a _).mp h⟩

theorem scan_hit_iff (a b : D.Address) (m : ℕ) :
    D.FirstBlockReturn a m ∧ D.scanAt a m = D.site b ↔
      m = D.scanTime a ∧ b = D.sigma a := by
  rw [D.scan_first_iff]
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨rfl,D.site_injective (e.symm.trans (D.scan_finish a))⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,D.scan_finish a⟩

theorem scan_terminal_tag (a : D.Address) :
    D.normalAfter (D.site a) = D.normalBefore (D.scanAt a (D.scanTime a)) ∧
    D.normalAfter (D.site a) ≠ D.rootTag ∧
    D.normalBefore (D.scanAt a (D.scanTime a)) ≠ D.rootTag := by
  rw [D.scan_finish]
  exact ⟨D.pre_sigma a,(D.normal_ends_ne_root _).2,(D.normal_ends_ne_root _).1⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
