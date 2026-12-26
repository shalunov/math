import IUBadForestPlay
import IUBadForestRounds

/-! Play two Bob strategies at the opposite ends of a labelled edge.
The first Alice moves choose this edge. Later Alice moves on one side
copy the preceding Bob move on the other side. -/
namespace IUA11.Shift
open Game
noncomputable section

abbrev BobRound := Bool → ℕ × ℕ
def attack (d : Bool) (r : BobRound) := (r d).1
def reply (d : Bool) (r : BobRound) := (r d).2

def copyMove (n : Bool → ℕ) (l : List BobRound) (d : Bool) : ℕ :=
  pack (l.length+1) fun w => match l.getLast? with
    | none => n d
    | some r => valMove (reply (!d) r) w.tail

def bobRound (n : Bool → ℕ) (s : Bool → Strategy) (l : List BobRound) : BobRound :=
  fun d => (copyMove n l d, s d (rounds (attack d) (reply d) l ++ [copyMove n l d]))

theorem bob_stream (i : I) (n : Bool → ℕ) (s : Bool → Strategy) :
    ∃ z : Bool → Play, ∀ d, follows 1 (s d) (z d) ∧ input i (z d) [i] = n d ∧
      ∀ (j : I) (w : Word), j ≠ i → input i (z d) (i :: j :: w) = input i (z (!d)) (j :: w) := by
  obtain ⟨r,hr⟩ := play (bobRound n s)
  have a (d k) : attack d (r k) = copyMove n (past r k) d := by rw [hr k]; rfl
  refine ⟨fun d => stream (attack d) (reply d) r,fun d => ⟨follows_bob ?_,?_,?_⟩⟩
  · intro k
    rw [a d k,hr k]
    rfl
  · change input i (stream (attack d) (reply d) r) [i] = n d
    rw [input,ite_eq_left rfl,stream_even,a,List.length_nil,past_nil]
    unfold copyMove
    rw [valMove_pack _ [i] (by simp)]
    rfl
  intro j w hj
  change input i (stream (attack d) (reply d) r) (i :: j :: w) =
    input i (stream (attack (!d)) (reply (!d)) r) (j :: w)
  rw [input,ite_eq_left rfl,stream_even,a,input,ite_eq_right hj,stream_odd]
  unfold copyMove
  rw [valMove_pack _ _ (by simp)]
  simp [past_succ,List.getLast?_append]

end
end IUA11.Shift
