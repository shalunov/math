import IU1077MarkProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M m : ℕ} (P : Spin G K)

def phase (m : ℕ) (i : ℤ) := (i%(m:ℤ)).toNat

theorem phase_period (m : ℕ) (i : ℤ) : phase m (i+m) = phase m i := by
  simp [phase]

theorem phase_lt (hm : 0 < m) (i : ℤ) : phase m i < m := by
  have := Int.emod_lt_of_pos i (show 0 < (m:ℤ) by omega)
  unfold phase
  omega

theorem phase_at {i : ℕ} (hi : i < m) : phase m (i:ℤ) = i := by
  rw [phase,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem phase_step (hm : 0 < m) {i j : ℤ} (h : phase m i = phase m j) :
    ∃ k : ℤ, j = i+k*m := by
  have z : (m:ℤ) ≠ 0 := by omega
  have l := Int.emod_nonneg i z
  have r := Int.emod_nonneg j z
  unfold phase at h
  obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp (show i ≡ j [ZMOD (m:ℤ)] from by
    change i%(m:ℤ) = j%(m:ℤ)
    omega)
  exact ⟨k,by rw [mul_comm k]; omega⟩

theorem phase_different (hm : 3 ≤ m) {i j : ℤ} (h : phase m i = phase m j) :
    phase m (i+1) ≠ phase m (j-1) := by
  intro e
  obtain ⟨k,u⟩ := phase_step (by omega : 0 < m) h
  obtain ⟨l,t⟩ := phase_step (by omega : 0 < m) e
  have z : (m:ℤ) ∣ 2 := ⟨k-l,by rw [mul_comm,sub_mul]; omega⟩
  have := Int.le_of_dvd (by decide) z
  omega

theorem coded_scan (z : ℤ → G) (h : ∀ i, z (i+m) = z i)
    (hm : 3 ≤ m) (e : ∀ i j, P.closeJump (scan z) M i j → phase m i = phase m j) :
    P.Coded M (scan z) (scan z m) := by
  intro i j l
  have a := e i j l
  obtain ⟨k,v⟩ := phase_step (by omega : 0 < m) a
  refine ⟨⟨k,?_,?_⟩,fun b => phase_different hm a (e _ _ b)⟩
  · rw [v,scan_period z h]
  rw [show j+1 = i+1+k*m by omega, scan_period z h]

end
end IU1077.Spin
