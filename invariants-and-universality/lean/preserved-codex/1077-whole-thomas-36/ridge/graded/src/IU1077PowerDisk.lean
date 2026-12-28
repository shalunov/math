import IU1077TapeReduction
import IU1077PowerIndependence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

theorem power_tape (hp : 39 ≤ P.p.val) {k : ℕ} (hk : 0 < k) (u : Disk P.Label)
    (whole : ∀ c ∈ u, P.PureOne c.idx) :
    boundary P.relator u ≠ spell (repeatWord (tape (20*k+1)) P.p.val) := by
  intro he
  have odd := P.p.property.odd_of_ne_two (by omega)
  obtain ⟨a,h⟩ := P.power_segment odd u whole
    (by rw [he]; exact tape_nonzero k _ P.p.property.pos)
  rw [he,tape_read] at h
  apply no_periodic_infix k P.p.val [a] (by simp) hk
  rw [repeat_letter]
  have pre : replicate 20 a <+: replicate (P.p.val/2+1) a := by
    obtain ⟨v,e⟩ := Nat.exists_eq_add_of_le (show 20 ≤ P.p.val/2+1 by omega)
    rw [e,replicate_add]
    exact prefix_append ..
  exact pre.isInfix.trans h

def Beyond (u : Disk P.Label) := ∃ c ∈ u, ¬ P.PureOne c.idx

theorem disk_more (hp : 39 ≤ P.p.val) (bad : P.disk_failure) :
    ∃ (k : ℕ) (d : Disk P.Label), 0 < k ∧ P.Beyond d ∧
      boundary P.relator d = spell (repeatWord (tape (20*k+1)) P.p.val) ∧
      (∀ j ∈ complexity P.rank d, j ≤ k) := by
  obtain ⟨k,d,e,t,_⟩ := bad
  have ne : d ≠ [] := by
    rintro rfl
    exact tape_nonzero k _ P.p.property.pos e.symm
  obtain ⟨c,h⟩ := List.exists_mem_of_ne_nil d ne
  have a := t (P.rank c.idx) (by simp only [complexity,Multiset.mem_coe]; exact mem_map_of_mem h)
  have pos : 0 < k := by
    obtain ⟨n,e',_⟩ := P.occurs c.idx
    omega
  refine ⟨k,d,pos,?_,e,t⟩
  by_contra! q
  exact P.power_tape hp pos d (fun c h => Classical.byContradiction fun n => q ⟨c,h,n⟩) e

end
end IU1077.Graded.Parameters
