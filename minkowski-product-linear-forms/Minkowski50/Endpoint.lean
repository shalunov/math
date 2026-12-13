module

public import Minkowski50.Smath

@[expose] public section

open Real
namespace Inhomogeneous.Cert
noncomputable section

def ptOK (d z x y T R : ℕ) : Bool := decide
  (2*B*W*x*(d+1)*z + 4*B*W^2*d*H + d*W*x*(W+T)*y ≤
    4*B*W^2*d*x + 2*B*d*x*T*R)

def target (d z : ℕ) : ℝ := ((d:ℝ)+1)*unit z/d

set_option maxHeartbeats 600000 in
lemma point_sound {d z x y T R : ℕ} (hd : 0 < d) (hx : 0 < x)
    (hy : log (grad x) ≤ lg y) (hp : ptOK d z x y T R = true) :
    target d z ≤ bound (grad x) (unit T) (unit R) := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hW := Wpos
  have hH := Hpos
  have hB := Bpos
  have hX : (0:ℝ) < x := by exact_mod_cast hx
  have hq : (2:ℝ)*B*W*x*(d+1)*z + 4*B*W^2*d*H + (d:ℝ)*W*x*((W:ℝ)+T)*y ≤
      4*(B:ℝ)*W^2*d*x + 2*B*d*x*T*R := by
    unfold ptOK at hp
    exact_mod_cast of_decide_eq_true hp
  have hu := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+unit T by linarith [unit_nn T])
  unfold bound
  suffices hs : target d z ≤ 2-2/grad x-(1+unit T)*lg y/2 + unit T*unit R by
    linarith
  unfold target unit lg grad
  field_simp
  linarith only [hq]

def lowOK (d l t : ℕ) : Bool := decide (H*t^(d-1) ≤ l*W^(d-1))
def highOK (p h t : ℕ) : Bool := decide (h*W^p ≤ H*t^p)
def childOK (l t j : ℕ) : Bool := decide (4*W*j ≤ 3*l*t)

lemma low_sound {d l t : ℕ} {c u : ℝ} (hd : 1 < d) (hu : 0 ≤ u)
    (hl : grad l ≤ c) (hc : c ≤ u^(d-1)) (h : lowOK d l t = true) : unit t ≤ u := by
  have hW := Wpos
  have hH := Hpos
  have hq : (H:ℝ)*(t:ℝ)^(d-1) ≤ (l:ℝ)*W^(d-1) := by
    unfold lowOK at h
    exact_mod_cast of_decide_eq_true h
  have hs : (unit t)^(d-1) ≤ grad l := by
    rw [unit,grad,div_pow,div_le_div_iff₀ (pow_pos hW _) hH]
    simpa only [mul_comm (H:ℝ)] using hq
  exact le_of_pow_le_pow_left₀ (by omega : d-1 ≠ 0) hu (hs.trans (hl.trans hc))

lemma high_sound {p r h t : ℕ} {c u : ℝ} (hp : 0 < p) (hr : p ≤ r)
    (hu : 1 ≤ u) (hh : c ≤ grad h) (hc : u^r ≤ c) (ha : highOK p h t = true) :
    u ≤ unit t := by
  have hW := Wpos
  have hH := Hpos
  have hq : (h:ℝ)*(W:ℝ)^p ≤ (H:ℝ)*(t:ℝ)^p := by
    unfold highOK at ha
    exact_mod_cast of_decide_eq_true ha
  have hs : grad h ≤ (unit t)^p := by
    rw [unit,grad,div_pow,div_le_div_iff₀ hH (pow_pos hW _)]
    simpa only [mul_comm (H:ℝ)] using hq
  exact le_of_pow_le_pow_left₀ hp.ne' (unit_nn t)
    ((pow_le_pow_right₀ hu hr).trans (hc.trans (hh.trans hs)))

lemma child_sound {l t j : ℕ} {c u a : ℝ} (hl : grad l ≤ c) (ht : unit t ≤ u)
    (ha : 3*c*u/4 ≤ a) (h : childOK l t j = true) : grad j ≤ a := by
  have hW := Wpos
  have hH := Hpos
  have hq : 4*(W:ℝ)*j ≤ 3*(l:ℝ)*t := by
    unfold childOK at h
    exact_mod_cast of_decide_eq_true h
  have hs : grad j ≤ 3 * grad l * unit t / 4 := by
    unfold unit grad
    field_simp
    linarith only [hq]
  refine hs.trans (le_trans ?_ ha)
  have hl' : 0 ≤ grad l := div_nonneg (Nat.cast_nonneg _) hH.le
  have hu := (unit_nn _).trans ht
  have hc := hl'.trans hl
  have ht' := unit_nn t
  gcongr

end
end Inhomogeneous.Cert
