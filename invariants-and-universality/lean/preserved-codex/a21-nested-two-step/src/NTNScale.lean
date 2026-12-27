import IUBranch

/-! Synchronized numerical choices. The reciprocal debt is an arithmetic
target for the separation induction, without any claimed word metric estimate. -/
noncomputable section
open Function Filter Topology
namespace ToralAbC.Nested.Scale
def primeAbove (m : ℕ) := (Nat.exists_infinite_primes (m+1)).choose
theorem prime_gt (m : ℕ) : m < primeAbove m :=
  (Nat.exists_infinite_primes (m+1)).choose_spec.1
theorem prime_ok (m : ℕ) : (primeAbove m).Prime :=
  (Nat.exists_infinite_primes (m+1)).choose_spec.2

structure Bounds where
  p : ℕ
  R : ℕ
  E : ℕ
  debt : ℕ

def next (n : ℕ) (x : Bounds) : Bounds :=
  let p := primeAbove (4*x.R + x.p)
  let d := 8*p*x.debt
  let r := 1601*p*d+1
  ⟨p,r,x.E+10*r+2^(n+1)+1,d⟩

def data : ℕ → Bounds
  | 0 => ⟨2,128,3,16⟩
  | n+1 => next n (data n)

abbrev p (n : ℕ) := (data n).p
abbrev R (n : ℕ) := (data n).R
abbrev E (n : ℕ) := (data n).E
abbrev debt (n : ℕ) := (data n).debt

theorem p_prime (n : ℕ) : (p n).Prime := by
  cases n
  · exact Nat.prime_two
  · exact prime_ok _

theorem p_large (n : ℕ) : 2 ≤ p n := (p_prime n).two_le
theorem p_pos (n : ℕ) : 0 < p n := (p_prime n).pos

theorem p_bound (n : ℕ) : 4*R n+p n < p (n+1) := prime_gt _
theorem p_mono : StrictMono p :=
  strictMono_nat_of_lt_succ fun n => by have := p_bound n;omega
theorem debt_eq (n : ℕ) : debt (n+1) = 8*p (n+1)*debt n := rfl
theorem R_eq (n : ℕ) : R (n+1) = 1601*p (n+1)*debt (n+1)+1 := rfl
theorem E_eq (n : ℕ) : E (n+1) = E n + 10*R (n+1)+2^(n+1)+1 := rfl
theorem E_mono : StrictMono E :=
  strictMono_nat_of_lt_succ fun n => by rw [E_eq]; exact Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
theorem E_three (n : ℕ) : 3 ≤ E n := E_mono.monotone (Nat.zero_le n)
theorem debt_pos (n : ℕ) : 0 < debt n := by
  induction n with
  | zero => exact (by decide : 0 < (16:ℕ))
  | succ n ih => rw [debt_eq]; have := p_pos (n+1); positivity
theorem R_bound (n : ℕ) : 7 * debt n ≤ R n := by
  cases n with
  | zero => exact (by decide : 7*16 ≤ (128:ℕ))
  | succ n =>
    rw [R_eq]
    have := Nat.mul_le_mul_right (debt (n+1)) (p_large (n+1))
    linarith
theorem separation_parameters (n : ℕ) :
    4*R n < p (n+1) ∧ 40*p (n+1)*debt n ≤ R (n+1) ∧
    7*debt n ≤ R n ∧ E n < E (n+1) ∧
    max (10*R (n+1)) (2^(n+1)) < 2^E (n+1) ∧
    4*R (n+1) < p (n+2) ∧ 40^2*p (n+2)*p (n+1)*debt n < R (n+2) := by
  have h := p_bound n
  have h' := p_bound (n+1)
  refine ⟨by omega,?_,R_bound n,E_mono (by omega),?_,(Nat.le_add_right _ _).trans_lt h',?_⟩
  · rw [R_eq,debt_eq]
    have hx := Nat.mul_le_mul_right (p (n+1)*debt n) (p_large (n+1))
    linarith [Nat.zero_le (p (n+1)*debt n)]
  · apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    rw [E_eq]; apply le_trans _ (Nat.le_succ _); exact max_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  · rw [R_eq (n+1),debt_eq (n+1),debt_eq n]
    have hx := Nat.mul_le_mul_right (p (n+2)*p (n+1)*debt n) (p_large (n+2))
    rw [show n+1+1=n+2 by rfl]; linarith [Nat.zero_le (p (n+2)*p (n+1)*debt n)]

theorem R_pos (n : ℕ) : 0 < R n := by
  have := debt_pos n;have := R_bound n;omega

theorem margin_sum : Summable (fun n => (1:ℝ)/p n) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1))
  intro n
  have h : 2^n ≤ p n := by
    induction n with
    | zero => simp [p,data]
    | succ n ih =>
      rw [pow_succ]
      have := (separation_parameters n).1
      have hr : p n ≤ R n := by
        cases n with
        | zero => exact (by decide : (2:ℕ) ≤ 128)
        | succ n => rw [R_eq]; linarith [Nat.le_mul_of_pos_right (p (n+1)) (debt_pos (n+1))]
      omega
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

def size (n : ℕ) := 2^(4*E n)
def rows (n r : ℕ) := size n ^ (r+1)

theorem initial : rows 0 0 = 2^12 := rfl
theorem size_half (n : ℕ) : size n = 2 * 2^(4*E n-1) := by
  unfold size
  rw [← pow_succ',Nat.sub_add_cancel (by have := E_three n;omega)]

theorem rows_dvd {n r t : ℕ} (hrt : r ≤ t) : rows n r ∣ rows (n+1) t := by
  unfold rows size
  rw [← pow_mul,← pow_mul]
  exact pow_dvd_pow 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (E_mono.monotone (by omega)))
    (by omega))

def Jmin (n : ℕ) := 2^(2*R (n+1)^2+1)
def repeatCount (n : ℕ) := 2^(8*Jmin n ^ 6 + 2^(8*E n) + 2)

theorem Jmin_big (n : ℕ) : 2*R (n+1)^2 < Jmin n :=
  lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self

theorem repeat_bound (n : ℕ) :
    max (8*Jmin n^6) (2^(8*E n)) ≤ repeatCount n := by
  apply le_trans _ Nat.lt_two_pow_self.le
  exact le_trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

end ToralAbC.Nested.Scale
