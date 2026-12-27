import IU1077WireReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The scan uses powers of blockNext alone. -/
def scanAt (a : D.Address) (k : ℕ) := (D.blockNext : D.Occ → D.Occ)^[k] (D.site a)

def scanTime : D.Address → ℕ
  | .inl (u,j) => if j = 2 then 2 * D.stemWidth u + 1 else 1
  | .inr _ => 1

theorem scanTime_pos (a : D.Address) : 0 < D.scanTime a := by
  rcases a with ⟨u,j⟩|k
  · rw [scanTime]
    split <;> omega
  exact Nat.zero_lt_one

theorem scan_start (a : D.Address) : D.scanAt a 0 = D.site a := rfl

theorem scan_step (a : D.Address) (k : ℕ) :
    D.scanAt a (k+1) = D.blockNext (D.scanAt a k) :=
  Function.iterate_succ_apply' _ _ _

theorem scan_power (a : D.Address) (k : ℕ) :
    (D.blockNext ^ k) (D.site a) = D.scanAt a k := by
  rw [Equiv.Perm.coe_pow]
  rfl

variable (u : D.Face)

theorem scan_rim_start (j : Fin 3) :
    D.site (D.onRim u j) = D.localOcc u (D.localRim u j) :=
  (D.local_rim_pos u j).symm

theorem scan_in_face (j : Fin 3) (k : ℕ) :
    ∃! q : D.LocalCorner u, D.scanAt (D.onRim u j) k = D.localOcc u q := by
  induction k with
  | zero =>
    rw [D.scan_start,D.scan_rim_start]
    exact ⟨_,rfl,fun _ h => (D.local_injective u h).symm⟩
  | succ k ih =>
    obtain ⟨q,e,_⟩ := ih
    rw [D.scan_step,e,(D.blockNext_face u q).1]
    exact ⟨_,rfl,fun _ h => (D.local_injective u h).symm⟩

theorem scan_in_bounds (j : Fin 3) (k : ℕ) :
    let i := D.scanAt (D.onRim u j) k
    D.offset u.val ≤ i.val ∧ i.val < D.offset (u.val+1) := by
  obtain ⟨q,e,_⟩ := D.scan_in_face u j k
  rw [e]
  exact D.local_bounds u q

theorem scan_nonfree_mate {i j : D.Occ} (e : D.bankMate i = some j) :
    D.StemOcc i ∧ ¬ D.FreeOcc i :=
  ⟨(D.bank_defined i).mp ⟨j,e⟩,fun h => h j ((D.bank_some _ _).mp e)⟩

/-- The only free occurrences in a face block are its three rim slots. -/
theorem scan_local_free (q : D.LocalCorner u) :
    D.FreeOcc (D.localOcc u q) ↔
      D.stemWidth u ≤ q.val ∧ q.val ≤ D.stemWidth u + 2 := by
  rcases D.local_layout u q with ⟨t,rfl⟩|⟨j,rfl⟩|⟨t,rfl⟩
  · have ht : t.val < D.stemWidth u := t.isLt
    exact ⟨fun h => ((D.scan_nonfree_mate (D.local_mates u t).1).2 h).elim,
      fun he => (Nat.not_le_of_lt ht he.1).elim⟩
  · have free := D.site_free (D.onRim u j)
    rw [D.scan_rim_start] at free
    refine ⟨fun _ => ?_,fun _ => free⟩
    simp only [localRim]
    omega
  · have ht : t.val < D.stemWidth u := t.isLt
    refine ⟨fun h => ((D.scan_nonfree_mate (D.local_mates u t).2).2 h).elim,?_⟩
    simp only [localRear]
    omega

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
