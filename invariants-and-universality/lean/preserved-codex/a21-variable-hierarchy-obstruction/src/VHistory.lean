import SWScheduled

/-! Active height on the positive enumeration of the original tree. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable (T : Trees)

def label (i : ℕ) := node (active T (i+1))

def rank : ℕ → ℕ
  | 0 => 0
  | n+1 => max (rank n) (label T n).length

theorem rank_mono : Monotone (rank T) :=
  monotone_nat_of_le_succ fun n => by rw [rank]; exact le_max_left _ _

theorem label_bound {i n : ℕ} (hi : i < n) : (label T i).length ≤ rank T n :=
  le_trans (show (label T i).length ≤ rank T (i+1) by rw [rank]; exact le_max_right _ _)
    (rank_mono T hi)

theorem rank_step (n : ℕ) : rank T (n+1) = rank T n ∨ rank T (n+1) = rank T n+1 := by
  have hl : (label T n).length ≤ rank T n + 1 := by
    by_contra! hn
    obtain ⟨hp,hlt⟩ := earlier T _ (active_pos T n) (rank T n + 1) (by omega) hn
    obtain ⟨i,hi⟩ := (enumerates T).mp hp
    have hh := (active_increasing T).lt_iff_lt.mp (hi.trans_lt hlt)
    have he := label_bound T (show i < n by omega)
    unfold label at hn
    rw [label,hi,show node (Encodable.encode ((node (active T (n+1))).take (rank T n+1))) =
      (node (active T (n+1))).take (rank T n+1) by simp [node],List.length_take,
      min_eq_left hn.le] at he
    omega
  rw [rank]
  have := le_max_left (rank T n) (label T n).length
  omega

theorem label_level (n t : ℕ) (ht : 0 < t) :
    t ≤ rank T n ↔ ∃ i < n, (label T i).length = t := by
  constructor
  · induction n with
    | zero => simp [rank,ht.ne']
    | succ n ih =>
      intro h
      by_cases he : t ≤ rank T n
      · obtain ⟨i,hi,hl⟩ := ih he
        exact ⟨i,by omega,hl⟩
      · have hh := rank_step T n
        rw [rank] at h hh
        exact ⟨n,by omega,by omega⟩
  · rintro ⟨i,hi,rfl⟩; exact label_bound T hi

theorem covers (t : ℕ) : ∃ n, t ≤ rank T n := by
  by_cases ht : t = 0
  · exact ⟨0,ht.le.trans (Nat.zero_le _)⟩
  obtain ⟨u,hu,hm⟩ := T.property.2 t
  have he := Encodable.length_le_encode u
  have hp : Positive T (Encodable.encode u) := ⟨by omega,by simp [bits,node,hm]⟩
  obtain ⟨i,hi⟩ := (enumerates T).mp hp
  exact ⟨i+1,(label_level T _ _ (by omega)).mpr ⟨i,by omega,by simp [label,hi,node,hu]⟩⟩

theorem active_level (n t : ℕ) :
    (seen (cut (bits T) (active T n+1)) t).Nonempty ↔ t+1 ≤ rank T n := by
  rw [label_level T n _ (Nat.succ_pos _)]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hl,i,hi,rfl⟩ := (observed_at T n t u).mp hu
    exact ⟨i,hi,hl⟩
  · rintro ⟨i,hi,hl⟩
    exact ⟨label T i,(observed_at T n t _).mpr ⟨hl,i,hi,rfl⟩⟩

end ToralAbC.Nested.Variable
