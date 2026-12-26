import IUGameBasic

/-! Read a stream of simultaneous move records as a two-player game. -/
namespace IUA11.Shift
open Game

def stream {A : Type} (a b : A → ℕ) (z : ℕ → A) : Play :=
  fun k => if k % 2 = 0 then a (z (k/2)) else b (z (k/2))

@[simp] theorem stream_even {A : Type} (a b : A → ℕ) (z : ℕ → A) (n : ℕ) :
    stream a b z (2*n) = a (z n) := by simp [stream]
@[simp] theorem stream_odd {A : Type} (a b : A → ℕ) (z : ℕ → A) (n : ℕ) :
    stream a b z (2*n+1) = b (z n) := by
  rw [stream,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

def rounds {A : Type} (a b : A → ℕ) (l : List A) := l.flatMap fun t => [a t,b t]

theorem stream_history {A : Type} (a b : A → ℕ) (z : ℕ → A) (n : ℕ) :
    past (stream a b z) (2*n) = rounds a b (past z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,past_succ,past_succ,ih,past_succ]
    simp [rounds]

theorem follows_alice {A : Type} {s : Strategy} {a b : A → ℕ} {z : ℕ → A}
    (h : ∀ n, a (z n) = s (rounds a b (past z n))) :
    follows 0 s (stream a b z) := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = 2*n := ⟨k/2,by omega⟩
  rw [stream_even,stream_history]
  exact h n

theorem follows_bob {A : Type} {s : Strategy} {a b : A → ℕ} {z : ℕ → A}
    (h : ∀ n, b (z n) = s (rounds a b (past z n) ++ [a (z n)])) :
    follows 1 s (stream a b z) := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = 2*n+1 := ⟨k/2,by omega⟩
  rw [stream_odd,past_succ,stream_even,stream_history]
  exact h n

end IUA11.Shift
