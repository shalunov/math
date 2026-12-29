import RR.Tests
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum
namespace RR.Cube
noncomputable section
open scoped Classical
abbrev Point := ℕ → Set.Icc (0 : ℝ) 1

/-- A cut compares d times coordinate i plus v with u, with a direction flag.
The d=0 cases are harmless constant tests. -/
def code (i d u v j : ℕ) := Nat.pair i (Nat.pair d (Nat.pair u (Nat.pair v j)))
def ii (k : ℕ) := k.unpair.1
def dd (k : ℕ) := k.unpair.2.unpair.1
def uu (k : ℕ) := k.unpair.2.unpair.2.unpair.1
def vv (k : ℕ) := k.unpair.2.unpair.2.unpair.2.unpair.1
def side (k : ℕ) := k.unpair.2.unpair.2.unpair.2.unpair.2
def gap (a : Point) (k : ℕ) : ℝ :=
  let h := (dd k : ℝ) * (a (ii k)).val + vv k - uu k
  if side k = 0 then h else -h

def cuts (a : Point) : Record := {k | 0 < gap a k}

theorem bound_low (a : Point) (i d u v : ℕ) :
    code i d u v 0 ∈ cuts a ↔ (u : ℝ) < d * (a i).val + v := by
  simp [cuts,gap,ii,dd,uu,vv,side,code]

theorem bound_high (a : Point) (i d u v : ℕ) :
    code i d u v 1 ∈ cuts a ↔ (d : ℝ) * (a i).val + v < u := by
  simp [cuts,gap,ii,dd,uu,vv,side,code]

def shifted (k c t b : ℕ) :=
  if side k = 0 then code (ii k) (dd k*c) (uu k*c+t) (vv k*c) b
  else code (ii k) (dd k*c) (uu k*c) (vv k*c+t) (1-b)

theorem shifted_low (a : Point) (k c t : ℕ) :
    shifted k c t 0 ∈ cuts a ↔ (t : ℝ) < (c : ℝ) * gap a k := by
  unfold shifted gap
  by_cases h : side k = 0
  · simp only [h,ite_true,bound_low,Nat.cast_add,Nat.cast_mul]
    constructor <;> intro u <;> linarith
  simp only [h,ite_false,show 1-0=1 from rfl,bound_high,Nat.cast_add,Nat.cast_mul]
  constructor <;> intro u <;> linarith

theorem shifted_high (a : Point) (k c t : ℕ) :
    shifted k c t 1 ∈ cuts a ↔ (c : ℝ) * gap a k < t := by
  unfold shifted gap
  by_cases h : side k = 0
  · simp only [h,ite_true,bound_high,Nat.cast_add,Nat.cast_mul]
    constructor <;> intro u <;> linarith
  simp only [h,ite_false,show 1-1=0 from rfl,bound_low,Nat.cast_add,Nat.cast_mul]
  constructor <;> intro u <;> linarith

theorem shifted_num {k c t : ℕ → ℕ} (a : Num k) (b : Num c) (e : Num t) (j : ℕ) :
    Num (fun n => shifted (k n) (c n) (t n) j) := by
  intro O
  have d := product (projL (projR (a O))) (b O)
  have u := product (projL (projR (projR (a O)))) (b O)
  have v := product (projL (projR (projR (projR (a O))))) (b O)
  have h := Check.eq (projR (projR (projR (projR (a O))))) (.const 0)
  have w := h.branch
    ((projL (a O)).pair (d.pair ((u.sum (e O)).pair (v.pair (.const j)))))
    ((projL (a O)).pair (d.pair (u.pair ((v.sum (e O)).pair (.const (1-j))))))
  convert w using 1
  funext n
  unfold shifted ii dd uu vv side code
  split <;> simp_all only

def pre (r : Tape) : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*pre r j + 2*tapeNat r j

theorem pre_num {m j : ℕ → ℕ} (a : Num m) (b : Num j) :
    Num (fun n => pre (m n).testBit (j n)) := by
  intro O
  exact loop (fun i n => pre i.testBit n)
    (fun i n v => 4*v + 2*tapeNat i.testBit n) .zero
    (.sum (product (.const 4) (projR .right))
      (product (.const 2) (digit_r .left (projL .right))))
    (fun _ _ => rfl) (a O) (b O)

theorem pre_eq {r s : Tape} {j : ℕ} (h : ∀ i < j, r i = s i) : pre r j = pre s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pre,pre,ih (fun i hi => h i (by omega)),tapeNat,tapeNat,h j (by omega)]

theorem scale_num {n j : ℕ → ℕ} (a : Num n) (b : Num j) :
    Num (fun t => n t * 4^(j t)) := by
  intro O
  have h : ActualTotalRecursiveIn O (fun t => 4^(j t)) := by
    simp_rw [show ∀ k : ℕ, 4^k = 2^(2*k) from fun k => by rw [pow_mul];rfl]
    exact twoPow (product (.const 2) (b O))
  exact product (a O) h

end
end RR.Cube
