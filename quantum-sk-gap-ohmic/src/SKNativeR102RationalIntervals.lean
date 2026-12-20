module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace SKCold.R102Threshold

/-- Exact rational endpoints. The only irrational operation is enclosed
using integer square root; no floating-point arithmetic enters. -/
structure QInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

namespace QInterval

def Contains (P : QInterval) (x : ℝ) : Prop := (P.lo:ℝ)≤x ∧ x≤(P.hi:ℝ)

def point (q : ℚ) : QInterval := ⟨q,q⟩
def add (P Q : QInterval) : QInterval := ⟨P.lo+Q.lo,P.hi+Q.hi⟩
def sub (P Q : QInterval) : QInterval := ⟨P.lo-Q.hi,P.hi-Q.lo⟩
def mul (P Q : QInterval) : QInterval :=
  ⟨min (min (P.lo*Q.lo) (P.lo*Q.hi)) (min (P.hi*Q.lo) (P.hi*Q.hi)),
    max (max (P.lo*Q.lo) (P.lo*Q.hi)) (max (P.hi*Q.lo) (P.hi*Q.hi))⟩
def reciprocal (Q : QInterval) : QInterval := ⟨Q.hi⁻¹,Q.lo⁻¹⟩

theorem point_sound (q : ℚ) : (point q).Contains (q:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_sound {P Q : QInterval} {x y : ℝ} (hx : P.Contains x) (hy : Q.Contains y) :
    (add P Q).Contains (x+y) := by
  simpa only [Contains,add,Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem sub_sound {P Q : QInterval} {x y : ℝ} (hx : P.Contains x) (hy : Q.Contains y) :
    (sub P Q).Contains (x-y) := by
  simpa only [Contains,sub,Rat.cast_sub] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

private theorem linear_range (a l u y : ℝ) (hl : l≤y) (hu : y≤u) :
    min (a*l) (a*u)≤a*y ∧ a*y≤max (a*l) (a*u) := by
  by_cases ha : 0≤a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hu ha).trans (le_max_right _ _)⟩
  · have ha' : a≤0 := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

theorem mul_sound {P Q : QInterval} {x y : ℝ} (hx : P.Contains x) (hy : Q.Contains y) :
    (mul P Q).Contains (x*y) := by
  have h₁ := linear_range (P.lo:ℝ) (Q.lo:ℝ) (Q.hi:ℝ) y hy.1 hy.2
  have h₂ := linear_range (P.hi:ℝ) (Q.lo:ℝ) (Q.hi:ℝ) y hy.1 hy.2
  have h := linear_range y (P.lo:ℝ) (P.hi:ℝ) x hx.1 hx.2
  simp only [Contains,mul,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  rw [mul_comm y (P.lo:ℝ),mul_comm y (P.hi:ℝ),mul_comm y x] at h
  exact ⟨(min_le_min h₁.1 h₂.1).trans h.1,h.2.trans (max_le_max h₁.2 h₂.2)⟩

theorem reciprocal_sound {Q : QInterval} {y : ℝ} (hp : 0<Q.lo) (hy : Q.Contains y) :
    (reciprocal Q).Contains y⁻¹ := by
  have hlo : (0:ℝ)<Q.lo := by exact_mod_cast hp
  have hy₀ := hlo.trans_le hy.1
  have hhi := hy₀.trans_le hy.2
  simpa only [Contains,reciprocal,Rat.cast_inv] using
    And.intro ((inv_le_inv₀ hhi hy₀).2 hy.2) ((inv_le_inv₀ hy₀ hlo).2 hy.1)

def rootScale : ℕ := 10^22
def rootArg (q : ℚ) : ℕ := q.num.toNat*q.den*rootScale^2
def rootDen (q : ℚ) : ℕ := q.den*rootScale
def sqrtLo (q : ℚ) : ℚ := (Nat.sqrt (rootArg q):ℚ)/(rootDen q:ℚ)
def sqrtHi (q : ℚ) : ℚ := (Nat.sqrt (rootArg q)+1:ℕ)/(rootDen q:ℚ)

private theorem rootArg_real {q : ℚ} (hq : 0≤q) :
    (rootArg q:ℝ)=(q:ℝ)*(rootDen q:ℝ)^2 := by
  have hn : 0≤q.num := Rat.num_nonneg.mpr hq
  have hn' : (q.num.toNat:ℝ)=(q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hd : (q.den:ℝ)≠0 := by exact_mod_cast q.den_ne_zero
  rw [rootArg,rootDen,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,hn',Rat.cast_def]
  field_simp

theorem sqrt_point_sound {q : ℚ} (hq : 0≤q) :
    (sqrtLo q:ℝ)≤Real.sqrt (q:ℝ) ∧ Real.sqrt (q:ℝ)≤(sqrtHi q:ℝ) := by
  have hq' : (0:ℝ)≤q := by exact_mod_cast hq
  have hS : 0<rootScale := by norm_num [rootScale]
  have hdenNat : 0<rootDen q := Nat.mul_pos q.den_pos hS
  have hden : (0:ℝ)<rootDen q := by exact_mod_cast hdenNat
  have hlo : (0:ℝ)≤sqrtLo q := by
    simp only [sqrtLo,Rat.cast_div,Rat.cast_natCast]
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  have hhi : (0:ℝ)≤sqrtHi q := by
    simp only [sqrtHi,Rat.cast_div,Rat.cast_natCast]
    exact div_nonneg (Nat.cast_nonneg _) hden.le
  refine ⟨(Real.le_sqrt hlo hq').mpr ?_,Real.sqrt_le_iff.mpr ⟨hhi,?_⟩⟩
  · simp only [sqrtLo,Rat.cast_div,Rat.cast_natCast,div_pow]
    apply (div_le_iff₀ (pow_pos hden 2)).mpr
    rw [←rootArg_real hq]
    exact_mod_cast Nat.sqrt_le' (rootArg q)
  · simp only [sqrtHi,Rat.cast_div,Rat.cast_natCast,div_pow]
    apply (le_div_iff₀ (pow_pos hden 2)).mpr
    rw [←rootArg_real hq]
    exact_mod_cast (Nat.lt_succ_sqrt' (rootArg q)).le

def sqrt (P : QInterval) : QInterval := ⟨sqrtLo P.lo,sqrtHi P.hi⟩

theorem sqrt_sound {P : QInterval} {x : ℝ} (hp : 0≤P.lo) (hx : P.Contains x) :
    (sqrt P).Contains (Real.sqrt x) := by
  have hlo : (0:ℝ)≤P.lo := by exact_mod_cast hp
  have hhi : 0≤P.hi := by exact_mod_cast hlo.trans (hx.1.trans hx.2)
  exact ⟨(sqrt_point_sound hp).1.trans (Real.sqrt_le_sqrt hx.1),
    (Real.sqrt_le_sqrt hx.2).trans (sqrt_point_sound hhi).2⟩

/-- Independent stock Mathlib 20-digit π bracket, slightly wider than
the archived script's Machin enclosure. This is an exact rational
certificate, not a floating approximation. -/
def piBox : QInterval := ⟨3.14159265358979323846,3.14159265358979323847⟩

theorem piBox_sound : piBox.Contains Real.pi := by
  constructor
  · exact Real.pi_gt_d20.le
  · exact Real.pi_lt_d20.le

end QInterval
end SKCold.R102Threshold
end
#print axioms SKCold.R102Threshold.QInterval.mul_sound
#print axioms SKCold.R102Threshold.QInterval.sqrt_sound
#print axioms SKCold.R102Threshold.QInterval.piBox_sound
