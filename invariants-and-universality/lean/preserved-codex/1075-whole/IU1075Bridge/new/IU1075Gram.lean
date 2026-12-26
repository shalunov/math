import IU1075Cert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace IU1075.Cert

def digit (i k : Nat) : Int := (read 23 (rootCol i) k : Int) - 4194304

theorem isum_eq (f : Nat → Int) (n : Nat) :
    isum f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [isum,ih,Fin.sum_univ_castSucc]
    rfl

theorem gram_eq (i j : Nat) :
    gram i j = ∑ k : Fin 112, digit i k * digit j k := by
  suffices h : ∀ n : Nat,
      ((acc (rootCol i) (rootCol j) n + n*4194304^2 : Nat) : Int)
        - ((4194304*(colsum (rootCol i) n + colsum (rootCol j) n) : Nat) : Int) =
        ∑ k : Fin n, digit i k * digit j k from h 112
  intro n
  induction n with
  | zero => simp [colsum,acc]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change _ = (∑ k : Fin n, digit i k * digit j k) + digit i n * digit j n
    rw [← ih,acc,colsum,colsum,digit,digit]
    push_cast
    ring

theorem all_eq (i n : Nat) (h : allOK i n = true) (j : Nat) (hj : j < n) :
    pairOK i j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allOK,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · exact ih h.1 he
    exact h.2

set_option maxRecDepth 8192 in
theorem cap : isum budget 121 = 10052709300 := by decide +kernel

end IU1075.Cert
