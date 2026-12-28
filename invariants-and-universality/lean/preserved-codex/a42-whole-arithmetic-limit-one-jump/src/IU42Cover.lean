/-
Two plays against a fixed second-player strategy. The record at the
start of each round contains the two actual histories and the next
left endpoint. The false side is the first play.
-/
import IU42Forcing

open IUA11.Game
set_option autoImplicit false
noncomputable section
namespace IUA42.IntervalGame

structure Frame where
  log : Bool → List ℕ
  lo : ℕ

def middle (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) :=
  max (z.lo + 1) (threshold s n (z.log true) i)

def pushLeft (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) :=
  forceAt s n (z.log false) i z.lo (middle s n i z)

def high (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) :=
  max (middle s n i z + 1)
    (both s (n+1) (nextHist s (z.log false) (pushLeft s n i z)))

def push (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) (t : Bool) :=
  bif t then forceAt s n (z.log true) i (middle s n i z) (high s n i z)
  else pushLeft s n i z

def target (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) (t : Bool) : IV :=
  bif t then (middle s n i z, high s n i z) else (z.lo, middle s n i z)

def step (s : Strategy) (n : ℕ) (i : Bool) (z : Frame) : Frame :=
  ⟨fun t => nextHist s (z.log t) (push s n i z t),high s n i z⟩

def start (s : Strategy) : Frame := ⟨fun _ => [],both s 0 []⟩
def frame (s : Strategy) (x : Tape) : ℕ → Frame :=
  Nat.rec (start s) (fun n z => step s n (x n) z)

theorem guard (s : Strategy) (x : Tape) (n : ℕ) :
    both s n ((frame s x n).log false) ≤ (frame s x n).lo := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem pushed (s : Strategy) (x : Tape) (n : ℕ) (t : Bool) :
    Realizes s n ((frame s x n).log t) (x n)
      (target s n (x n) (frame s x n) t) (push s n (x n) (frame s x n) t) := by
  let z := frame s x n
  have hl : z.lo < middle s n (x n) z := Nat.lt_of_succ_le (le_max_left _ _)
  have hr : middle s n (x n) z < high s n (x n) z := Nat.lt_of_succ_le (le_max_left _ _)
  cases t
  · exact forceAt_ok (le_trans (le_both _ _ _ _) (guard s x n)) hl.le
  · exact forceAt_ok (le_max_right _ _) hr.le

theorem frame_use (s : Strategy) (n : ℕ) :
    ∀ x u, Initial n x u → frame s x n = frame s u n := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro x u h
    change step s n (x n) (frame s x n) = step s n (u n) (frame s u n)
    rw [h n (by omega),ih x u (h.mono (Nat.le_succ n))]

def forcedA (s : Strategy) (x : Tape) (t : Bool) (n : ℕ) :=
  push s n (x n) (frame s x n) t

def forcedB (s : Strategy) (x : Tape) (t : Bool) (n : ℕ) :=
  answer s ((frame s x n).log t) (forcedA s x t n)

def coverPlay (s : Strategy) (x : Tape) (t : Bool) :=
  roll (forcedA s x t) (forcedB s x t)

theorem cover_hist (s : Strategy) (x : Tape) (t : Bool) (n : ℕ) :
    history (coverPlay s x t) n = (frame s x n).log t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_succ,ih,coverPlay,p_roll,q_roll]
    rfl

theorem cover_follows (s : Strategy) (x : Tape) (t : Bool) :
    follows 1 s (coverPlay s x t) := by
  apply follows_q
  intro n
  rw [cover_hist,coverPlay,p_roll,q_roll]
  rfl

theorem cover_legal (s : Strategy) (x : Tape) (t : Bool) : Legal (coverPlay s x t) := by
  intro n
  rw [coverPlay,p_roll]
  exact (pushed s x n t).2.1

theorem cover_first (s : Strategy) (x : Tape) (t : Bool) : firstOut (coverPlay s x t) = x := by
  funext n
  rw [firstOut,coverPlay,p_roll]
  exact (pushed s x n t).1

theorem cover_hits (s : Strategy) (x : Tape) (t : Bool) (n : ℕ) :
    selection (coverPlay s x t) n = target s n (x n) (frame s x n) t := by
  rw [selection,coverPlay,p_roll,q_roll]
  exact (pushed s x n t).2.2

theorem endpoint_step (s : Strategy) (x : Tape) (n : ℕ) :
    (frame s x n).lo < (frame s x (n+1)).lo := by
  have hl : (frame s x n).lo < middle s n (x n) (frame s x n) := Nat.lt_of_succ_le (le_max_left _ _)
  exact lt_trans hl (show middle s n (x n) (frame s x n) < high s n (x n) (frame s x n)
    from Nat.lt_of_succ_le (le_max_left _ _))

theorem covers (s : Strategy) (x : Tape) {m v : ℕ} (h : (frame s x m).lo ≤ v) :
    ∃ n ≥ m, ∃ t, InIV v (selection (coverPlay s x t) n) := by
  have ub (n : ℕ) : n ≤ (frame s x n).lo := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact lt_of_le_of_lt ih (endpoint_step _ _ _)
  have hs : ∃ n, m ≤ n ∧ v ≤ (frame s x (n+1)).lo :=
    ⟨m+v,by omega,le_trans (by omega : v ≤ m+v+1) (ub _)⟩
  let n := Nat.find hs
  have hn : m ≤ n ∧ v ≤ (frame s x (n+1)).lo := Nat.find_spec hs
  have hl : (frame s x n).lo ≤ v := by
    by_cases he : n = m
    · rw [he]; exact h
    · have hp := Nat.find_min hs (show n-1 < n by omega)
      have hpre : ¬ v ≤ (frame s x (n-1+1)).lo := fun h' => hp ⟨by omega,h'⟩
      rw [show n-1+1 = n by omega] at hpre
      omega
  refine ⟨n,hn.1,?_⟩
  by_cases hv : v ≤ middle s n (x n) (frame s x n)
  · exact ⟨false,by rw [cover_hits]; exact ⟨hl,hv⟩⟩
  · exact ⟨true,by rw [cover_hits]; exact ⟨le_of_not_ge hv,hn.2⟩⟩

theorem reply_use (s : Strategy) (t : Bool) (n : ℕ) : FinUse fun x => forcedB s x t n := by
  refine ⟨n+1,fun x u h => ?_⟩
  dsimp only [forcedB,forcedA]
  rw [h n (by omega),frame_use s n x u (h.mono (Nat.le_succ n))]

theorem cover_map (s : Strategy) (t : Bool) : FinMap fun x => secondOut (coverPlay s x t) := by
  intro i
  have h := reply_use s t i.unpair.2
  have hh := h.post fun b => bif i.unpair.1 == 0 then (reply i.unpair.2 b).1
    else (reply i.unpair.2 b).2.1
  simpa only [secondOut,join,coverPlay,q_roll] using hh

theorem endpoint_bound (s : Strategy) :
    ∃ b : SeqNat, ∀ m x, (frame s x m).lo ≤ b m := by
  have h (m : ℕ) : FinUse (fun x => (frame s x m).lo) :=
    ⟨m,fun x u he => congrArg Frame.lo (frame_use s m x u he)⟩
  choose b hb using fun m => (h m).bdd
  exact ⟨b,hb⟩

end IUA42.IntervalGame
