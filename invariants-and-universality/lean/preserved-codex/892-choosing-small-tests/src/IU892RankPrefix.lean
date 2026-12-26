import IU892RankBin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
namespace IU892Transfer
open IU823FO IU821FO Classical
universe u
variable {M : Model.{u}}

theorem rank_div (r : M.obj) (i : N M) :
    div2 (rank r (S i)) = cp (rank r i) (bit (expand r) i) := by
  rw [rank_s, expand_bit]
  unfold halve digit
  split
  · exact div_odd _
  exact div_even _

theorem agree_rank {r s : M.obj} {i : N M} (h : rank r i = rank s i) :
    Agree (expand r) (expand s) i := by
  refine D.ind (r:=fun n : N M => rank r n = rank s n → Agree (expand r) (expand s) n)
    ?_ ?_ ?_ i h
  · let n := Num.norm (V.root M)
    exact ((rankD (V.const r) n).eq (rankD (V.const s) n)).imp
      (agreeD (RV.const (expand r)) (RV.const (expand s)) n)
  · exact fun _ j t => (lt0 j t).elim
  · intro n ih ag
    have t := congrArg div2 ag
    rw [rank_div,rank_div] at t
    obtain ⟨u,v⟩ := cp_inj t
    intro j l
    rcases ltS.mp l with rfl|l
    · exact v
    exact ih u j l

theorem narrow {p q i j a d : N M} (lt : times p j < times i q) (wide : times q j < d)
    (left : times a q ≤ times p d) (right : times i d < times (S a) j) :
    False := by
  have u := times_le d (Sle.mpr lt)
  rw [time_succ,times_rotate p,times_rotate i] at u
  have l := times_le j left
  rw [times_rotate a] at l
  have r := times_le q (le_of_lt right)
  rw [time_succ,times_plus,times_comm j q] at r
  exact nlt (ll (ll (monoL _ l) u) r) (strictR _ wide)

#print axioms agree_rank
#print axioms narrow
end IU892Transfer
