import Solution.Polynomial

/-! ## Implementing rational instructions on signed binary integer registers

The integer machine charges (W+2)^2 bit operations for a padded word
instruction, including multiplication and quotient with remainder. The
extra bits cover a sign and a carry. Rational simplification is programmed
explicitly. Each iteration of the bounded loop takes two Euclidean steps.
Inactive steps may be padded. -/
namespace Cube.Fit.Words
open Coin

/-- No change after the Euclidean algorithm terminates. -/
def next (p : ℕ × ℕ) := if p.1 = 0 then p else (p.2 % p.1,p.1)
def loop : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0,p => p
  | t+1,p => loop t (next (next p))

theorem next_spec (p : ℕ × ℕ) :
    Nat.gcd (next p).1 (next p).2 = Nat.gcd p.1 p.2 ∧
    (next p).1 ≤ p.1 ∧ (next p).2 ≤ max p.1 p.2 := by
  unfold next
  split
  · exact ⟨rfl,le_rfl,le_max_right ..⟩
  · rename_i h
    exact ⟨(Nat.gcd_rec _ _).symm,Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero h)),le_max_left ..⟩

theorem half (p : ℕ × ℕ) : 2*(next (next p)).1 ≤ p.1 := by
  by_cases h : p.1 = 0
  · simp [next,h]
  have l := Nat.mod_lt p.2 (Nat.pos_of_ne_zero h)
  simp only [next,ite_eq_right h]
  split
  · simp_all
  · rename_i hr
    have q := Nat.mod_lt p.1 (Nat.pos_of_ne_zero hr)
    change 2*(p.1 % (p.2 % p.1)) ≤ p.1
    by_cases e : 2*(p.2 % p.1) ≤ p.1
    · omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt l), Nat.mod_eq_of_lt (by omega)]
    omega

def within (w : ℕ) (p : ℕ × ℕ) := p.1 < 2^w ∧ p.2 < 2^w

lemma within_next {w p} (h : within w p) : within w (next p) :=
  ⟨Nat.lt_of_le_of_lt (next_spec p).2.1 h.1,
    Nat.lt_of_le_of_lt (next_spec p).2.2 (max_lt h.1 h.2)⟩

def safe (w : ℕ) : ℕ → ℕ × ℕ → Prop
  | 0,p => within w p
  | t+1,p => within w p ∧ within w (next p) ∧ safe w t (next (next p))

theorem loop_safe {w p} (t : ℕ) (h : within w p) : safe w t p := by
  induction t generalizing p with
  | zero => exact h
  | succ t ih => exact ⟨h,within_next h,ih (within_next (within_next h))⟩

theorem loop_eq {t : ℕ} (p : ℕ × ℕ) (h : p.1 < 2^t) : loop t p = (0,Nat.gcd p.1 p.2) := by
  induction t generalizing p with
  | zero =>
    have e : p.1 = 0 := by simpa using h
    exact Prod.ext e (by simp [loop,e])
  | succ t ih =>
    rw [pow_succ] at h
    have a := half p
    rw [loop,ih _ (by omega),(next_spec _).1,(next_spec _).1]

inductive Op | plus | minus | times | divide

def Op.val : Op → ℚ → ℚ → ℚ
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)
  | .divide => (· / ·)

def raw (op : Op) (x y : ℚ) : ℤ × ℤ :=
  match op with
  | .plus => (x.num * y.den + y.num * x.den, (x.den:ℤ)*y.den)
  | .minus => (x.num * y.den - y.num * x.den, (x.den:ℤ)*y.den)
  | .times => (x.num * y.num, (x.den:ℤ)*y.den)
  | .divide => (x.num * y.den, (x.den:ℤ)*y.num)

def code (x : ℚ) := (x.num,x.den)

theorem raw_value (op : Op) (x y : ℚ) :
    Rat.divInt (raw op x y).1 (raw op x y).2 = op.val x y := by
  have h : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have k : (y.den:ℤ) ≠ 0 := by exact_mod_cast y.den_nz
  cases op <;> simp only [raw,Op.val]
  · rw [← Rat.divInt_add_divInt _ _ h k,Rat.num_divInt_den,Rat.num_divInt_den]
  · rw [← Rat.divInt_sub_divInt _ _ h k,Rat.num_divInt_den,Rat.num_divInt_den]
  · rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]
  · rw [← Rat.divInt_mul_divInt,← Rat.inv_divInt y.num (y.den:ℤ),Rat.num_divInt_den,Rat.num_divInt_den,div_eq_mul_inv]

def args (r : ℤ × ℤ) := (r.2.natAbs,r.1.natAbs)

theorem raw_width {x y b} (hx : Small b x) (hy : Small b y) (op : Op) :
    within (2*b+2) (args (raw op x y)) := by
  have xy := cross hx hy
  have yx := cross hy hx
  have xx : (x.num*y.num).natAbs ≤ 2^(b+b) := by
    rw [Int.natAbs_mul,pow_add];exact Nat.mul_le_mul hx.1 hy.1
  have yy : ((x.den:ℤ)*y.den).natAbs ≤ 2^(b+b) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul hx.2 hy.2
  have plus := Int.natAbs_add_le (x.num*y.den) (y.num*x.den)
  have minus := Int.natAbs_sub_le (x.num*y.den) (y.num*x.den)
  have pos : 0 < (2:ℕ)^(b+b) := by positivity
  unfold within
  rw [two_mul b,pow_add 2 (b+b) 2,show (2:ℕ)^2 = 4 by rfl]
  cases op <;> simp only [args,raw]
  all_goals first | omega | rw [mul_comm (x.den:ℤ)]; omega

def reduce (w : ℕ) (r : ℤ × ℤ) : ℤ × ℕ :=
  if r.2 = 0 then (0,1)
  else
    let g := (loop w (args r)).2
    (r.2.sign*r.1/(g:ℤ), r.2.natAbs/g)

theorem reduce_eq {w r} (h : within w (args r)) :
    reduce w r = code (Rat.divInt r.1 r.2) := by
  rw [reduce,loop_eq _ h.1]
  by_cases e : r.2 = 0
  · simp [e,code]
  · simp [e,code,Rat.num_divInt,Rat.den_divInt,Int.gcd,args]

/-- At most 24 instructions for input, cross products, sign handling,
    two final exact quotients and output. Up to eight instructions per
    double step for zero tests, remainders and register moves. -/
def cost (w : ℕ) := (24+8*(w+2))*(w+2)^2

theorem cost_le (w : ℕ) : cost w ≤ tariff w := by
  unfold cost tariff
  rw [pow_succ _ 2,← mul_assoc,mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem arithmetic {x y b} (hx : Small b x) (hy : Small b y) (op : Op) :
    let w := 2*b+2
    let r := raw op x y
    safe w w (args r) ∧ reduce w r = code (op.val x y) ∧ cost (2*b) ≤ tariff (2*b) := by
  have h := raw_width hx hy op
  exact ⟨loop_safe _ h,(reduce_eq h).trans (congrArg code (raw_value _ _ _)),cost_le _⟩

theorem compare {x y b} (hx : Small b x) (hy : Small b y) :
    (x.num*y.den).natAbs ≤ 2^(2*b) ∧ (y.num*x.den).natAbs ≤ 2^(2*b) ∧
    (x ≤ y ↔ x.num*y.den ≤ y.num*x.den) ∧ (x < y ↔ x.num*y.den < y.num*x.den) := by
  rw [two_mul]
  exact ⟨cross hx hy,cross hy hx,Rat.le_iff x y,Rat.lt_iff x y⟩
end Cube.Fit.Words
