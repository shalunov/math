import IU1077ReturnInterior
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A strictly positive return with no earlier positive free iterate. -/
def FirstFree (a : D.Address) (m : ℕ) : Prop :=
  0 < m ∧ D.FreeOcc (D.stage a m) ∧
    ∀ k : ℕ, 0 < k → k < m → ¬ D.FreeOcc (D.stage a k)

def FirstHit (a b : D.Address) (m : ℕ) : Prop :=
  D.FirstFree a m ∧ D.stage a m = D.site b

theorem firstFree_iff (a : D.Address) (m : ℕ) : D.FirstFree a m ↔ m = D.returnIndex a := by
  have p : 0 < D.returnIndex a := Nat.succ_pos _
  have f : D.FreeOcc (D.stage a (D.returnIndex a)) := D.stage_exit a ▸ D.site_free _
  constructor
  · rintro ⟨hm,h,no⟩
    rcases lt_trichotomy m (D.returnIndex a) with e|e|e
    · exact ((D.stage_early a m hm e).2 h).elim
    · exact e
    exact (no _ p e f).elim
  rintro rfl
  exact ⟨p,f,fun k hk lt => (D.stage_early a k hk lt).2⟩

theorem firstHit_iff (a b : D.Address) (m : ℕ) :
    D.FirstHit a b m ↔ b = D.pair a ∧ m = D.returnIndex a := by
  rw [FirstHit,D.firstFree_iff]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨D.site_injective (h.symm.trans (D.stage_exit a)),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,D.stage_exit a⟩

theorem firstHit_word_iff (a b : D.Address) (m : ℕ) :
    D.FirstHit a b m ↔ ∃ w : List (Hue × D.Occ), ∃ n : ℕ,
      D.Follows (D.site a) w (D.site b) ∧ w.map Prod.fst = colours n ∧
      w.length = 2*n+1 ∧ m = n+1 := by
  rw [D.firstHit_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨p,c,l,_⟩ := D.returnWord_read a
    exact ⟨D.returnWord a,D.bankHops a,p,c,l,rfl⟩
  rintro ⟨w,n,p,c,_,rfl⟩
  obtain ⟨e,_,hn⟩ := D.returnWord_unique a b w n p c
  exact ⟨e,congrArg Nat.succ hn⟩

theorem firstHit_one (a b : D.Address) :
    D.FirstHit a b 1 ↔ D.Stroke .raw (D.site a) (D.site b) := by
  constructor
  · intro h
    obtain ⟨e,hn⟩ := (D.firstHit_iff a b 1).mp h
    have hz : D.bankHops a = 0 := by unfold returnIndex at hn; omega
    have last := (D.stage_read a).1
    rw [hz] at last
    rw [e]
    exact (D.rawMate_eq _ _).mp last
  intro h
  apply (D.firstHit_word_iff a b 1).mpr
  refine ⟨[(.raw,D.site b)],0,?_,rfl,rfl,rfl⟩
  rw [Follows,Follows]
  exact ⟨h,rfl⟩

theorem immediate_iff (a : D.Address) :
    D.bankHops a = 0 ↔ D.rawMate (D.site a) = D.site (D.pair a) := by
  rw [D.rawMate_eq,← D.firstHit_one,D.firstHit_iff,returnIndex]
  simp [eq_comm]

theorem return_index_unique (a : D.Address) :
    ∃! m, D.FirstFree a m := by
  simp only [D.firstFree_iff]
  exact ⟨_,rfl,fun _ h => h⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
