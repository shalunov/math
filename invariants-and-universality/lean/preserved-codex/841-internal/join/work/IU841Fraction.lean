import IU841ZeroColumn
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {h : d.ZF} {p q t : Frac h}

theorem qmulLeft (a : Frac h) (le : p ≤ q) : a*p ≤ a*q := by
  change a.n * p.n * (a.d * q.d) ≤ a.n * q.n * (a.d * p.d)
  calc
    _ = a.n * a.d * (p.n * q.d) := by ac_rfl
    _ ≤ a.n * a.d * (q.n * p.d) := mul_le_mul_of_nonneg_left le (NN.nonneg _)
    _ = _ := by ac_rfl

theorem qmulRight (le : p ≤ q) (a : Frac h) : p*a ≤ q*a := by
  change p.n * a.n * (q.d * a.d) ≤ q.n * a.n * (p.d * a.d)
  calc
    _ = (p.n*q.d)*(a.n*a.d) := by ac_rfl
    _ ≤ (q.n*p.d)*(a.n*a.d) := mul_le_mul_of_nonneg_right le (NN.nonneg _)
    _ = _ := by ac_rfl

theorem qmulStrict (lt : p < q) (pos : 0 < t) : p*t < q*t := by
  change p.n * t.n * (q.d * t.d) < q.n * t.n * (p.d * t.d)
  calc
    _ = (p.n*q.d)*(t.n*t.d) := by ac_rfl
    _ < (q.n*p.d)*(t.n*t.d) := mul_lt_mul_of_pos_right lt (mul_pos ((Q.positive t).mp pos) t.pos)
    _ = _ := by ac_rfl

def recip (t : Frac h) (pos : 0 < t) : Frac h := ⟨t.d,t.n,(Q.positive t).mp pos⟩

theorem qmulSwap (pos : 0 < t) (p q : Frac h) :
    p*t < q ↔ p < q*(recip t pos) := by
  change p.n*t.n*q.d < q.n*(p.d*t.d) ↔ p.n*(q.d*t.n) < q.n*t.d*p.d
  rw [show p.n*t.n*q.d = p.n*(q.d*t.n) by ac_rfl,
      show q.n*(p.d*t.d) = q.n*t.d*p.d by ac_rfl]

theorem restore (pos : 0 < t) (p : Frac h) :
    (p * recip t pos)*t ≤ p ∧ p ≤ (p * recip t pos)*t := by
  have e : p.n*t.d*t.n*p.d = p.n*(p.d*t.n*t.d) := by ac_rfl
  exact ⟨e.le,e.ge⟩

theorem qmulSum (p q t : Frac h) :
    (p+q)*t ≤ p*t + q*t ∧ p*t + q*t ≤ (p+q)*t := by
  have e : (p.n*q.d+q.n*p.d)*t.n*(p.d*t.d*(q.d*t.d)) =
      (p.n*t.n*(q.d*t.d)+q.n*t.n*(p.d*t.d))*(p.d*q.d*t.d) := by
    rw [add_mul,add_mul,add_mul]
    congr 1 <;> ac_rfl
  exact ⟨e.le,e.ge⟩

theorem qmulUnit (t : Frac h) : (1 : Frac h)*t ≤ t ∧ t ≤ (1 : Frac h)*t := by
  have e : 1*t.n*t.d = t.n*(1*t.d) := by rw [one_mul,one_mul]
  exact ⟨e.le,e.ge⟩

theorem realReflect {p q : Frac h} (e : Mass.real p ≤ Mass.real q) : p ≤ q :=
  Q.le_of_not_lt (fun lt => (Mass.realLt lt).not_ge e)

theorem qltUpper {b : Money h} (pos : 0 < b) {q : Frac h}
    (nq : ¬q.below b.val) : 0 < q := by
  by_contra u
  have t := Mass.realLe (Q.le_of_not_lt u)
  rw [Mass.realZero] at t
  exact nq ((Mass.read_lt q b).mpr (lt_of_le_of_lt t pos))

theorem lowerFraction {b : Money h} (pos : 0 < b) :
    ∃ w : Frac h, 0 < w ∧ Mass.real w ≤ b := by
  obtain ⟨w,pw,t⟩ := Mass.gap pos
  rw [zero_add] at t
  exact ⟨w,pw,t⟩
end
end IU841.Link
