import IU1077ScanCases
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A local test on a proposed finite occurrence history. No target
address or return-time formula is included in the test. -/
def BlockHistory (a : D.Address) (m : ℕ) (q : Fin (m+1) → D.Occ) : Prop :=
  0 < m ∧ q 0 = D.site a ∧
    (∀ k : ℕ, ∀ hk : k < m, q ⟨k+1,by omega⟩ = D.blockNext (q ⟨k,by omega⟩)) ∧
    D.FreeOcc (q (Fin.last m)) ∧
    ∀ k : ℕ, ∀ hk : k < m, 0 < k → ¬ D.FreeOcc (q ⟨k,by omega⟩)

def scanHistory (a : D.Address) (k : Fin (D.scanTime a + 1)) := D.scanAt a k.val

theorem scan_history (a : D.Address) :
    D.BlockHistory a (D.scanTime a) (D.scanHistory a) := by
  refine ⟨D.scanTime_pos a,rfl,fun k _ => D.scan_step a k,?_,
    fun k hk pos => (D.scan_early a k pos hk).2⟩
  change D.FreeOcc (D.scanAt a (D.scanTime a))
  rw [D.scan_finish]
  exact D.site_free _

variable {D} {a : D.Address} {m : ℕ} {q : Fin (m+1) → D.Occ}

theorem BlockHistory.read (h : D.BlockHistory a m q) (k : ℕ) (hk : k ≤ m) :
    q ⟨k,by omega⟩ = D.scanAt a k := by
  induction k with
  | zero => exact h.2.1
  | succ k ih => rw [h.2.2.1 k hk,ih (by omega),D.scan_step]

theorem BlockHistory.first (h : D.BlockHistory a m q) : D.FirstBlockReturn a m := by
  refine ⟨h.1,?_,fun k pos hk => ?_⟩
  · rw [← h.read m le_rfl]
    exact h.2.2.2.1
  rw [← h.read k hk.le]
  exact h.2.2.2.2 k hk pos

theorem BlockHistory.identifies (h : D.BlockHistory a m q) :
    m = D.scanTime a ∧ q (Fin.last m) = D.site (D.sigma a) := by
  have e := (D.scan_first_iff _ _).mp h.first
  exact ⟨e,(h.read m le_rfl).trans ((congrArg (D.scanAt a) e).trans (D.scan_finish a))⟩

theorem BlockHistory.unique (h : D.BlockHistory a m q) {z : Fin (m+1) → D.Occ}
    (g : D.BlockHistory a m z) : q = z := by
  funext k
  exact (h.read k.val (Nat.le_of_lt_succ k.isLt)).trans
    (g.read k.val (Nat.le_of_lt_succ k.isLt)).symm

variable (D)

theorem scan_history_iff (a b : D.Address) (m : ℕ) :
    (∃! q : Fin (m+1) → D.Occ, D.BlockHistory a m q ∧ q (Fin.last m) = D.site b) ↔
    m = D.scanTime a ∧ b = D.sigma a := by
  constructor
  · rintro ⟨q,⟨h,e⟩,_⟩
    exact ⟨h.identifies.1,D.site_injective (e.symm.trans h.identifies.2)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨D.scanHistory a,⟨D.scan_history a,D.scan_finish a⟩,
    fun _ h => h.1.unique (D.scan_history a)⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
