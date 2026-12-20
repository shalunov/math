module
public import SKColdWindingUnimodal
public import SKColdWindingBlocks

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- The two terminal-block tails use disjoint signed rays. The coefficient is
exact mesh-width times period size, rather than a sign-loss factor of two. -/
theorem twoRayTerminalBlocks {h R β : ℝ} {r b c : ℕ}
    (hh : 0<h) (hr : 0<r) (hc : 0<c) (hβ : β=h*r)
    (hbR : R<h*(b:ℝ)) (hcR : R<h*(c:ℝ))
    (F : ℤ → ℝ≥0∞) (hF : Centered F) :
    ENNReal.ofReal β *
      ((∑' k : ℕ, F ((b+r*k+(r-1):ℕ):ℤ) / ENNReal.ofReal h) +
       (∑' k : ℕ, F (-((c+r*k+(r-1):ℕ):ℤ)) / ENNReal.ofReal h)) ≤ tail h R F := by
  let f := fun z : ℤ => if R < |h*(z:ℝ)| then F z else 0
  let p := fun n : ℕ => F (n:ℤ)
  let q := fun n : ℕ => F (-(n:ℤ))
  have hq : Antitone q := by
    intro m n hmn
    change F (-(n:ℤ))≤F (-(m:ℤ))
    have he (z : ℤ) : F (-z)=F z := hF.1 z
    simpa only [he] using hF.2 hmn
  have hpRay : (∑' n : ℕ,p (b+n)) ≤ ∑' n : ℕ,f n := by
    have he (n : ℕ) : p (b+n)=f ((b+n:ℕ):ℤ) := by
      change F ((b+n:ℕ):ℤ) = if R < |h*(((b+n:ℕ):ℤ):ℝ)| then F ((b+n:ℕ):ℤ) else 0
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      have hle : (b:ℝ)≤((b+n:ℕ):ℝ) := by push_cast; linarith [show (0:ℝ)≤n by positivity]
      rw [if_pos (hbR.trans_le (mul_le_mul_of_nonneg_left hle hh.le))]
    simp_rw [he]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => b+n)
      (fun _ _ e => Nat.add_left_cancel e) (fun n : ℕ => f n)
  have hqRay : (∑' n : ℕ,q (c+n)) ≤ ∑' n : ℕ,f (Int.negSucc n) := by
    have he (n : ℕ) : q (c+n)=f (Int.negSucc (c-1+n)) := by
      have hzn : Int.negSucc (c-1+n) = -((c+n:ℕ):ℤ) := by omega
      rw [hzn]
      unfold q f
      rw [Int.cast_neg,Int.cast_natCast,mul_neg,abs_neg,abs_of_nonneg (by positivity)]
      have hle : (c:ℝ)≤((c+n:ℕ):ℝ) := by push_cast; linarith [show (0:ℝ)≤n by positivity]
      rw [if_pos (hcR.trans_le (mul_le_mul_of_nonneg_left hle hh.le))]
    simp_rw [he]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => c-1+n)
      (fun _ _ e => Nat.add_left_cancel e) (fun n : ℕ => f (Int.negSucc n))
  have hshe : ((r:ℝ≥0∞)*ENNReal.ofReal h)=ENNReal.ofReal β := by
    rw [mul_comm,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hh.le,hβ]
  have hhne : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hScale (s : ℕ → ℝ≥0∞) :
      (r:ℝ≥0∞)*(∑' n : ℕ,s n)=
      ENNReal.ofReal β*(∑' n : ℕ,s n/ENNReal.ofReal h) := by
    rw [←hshe]
    simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
    calc
      _ = (r:ℝ≥0∞)*(∑' n : ℕ,s n)*(ENNReal.ofReal h*(ENNReal.ofReal h)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hhne ENNReal.ofReal_ne_top,mul_one]
      _ = _ := by ac_rfl
  have hp := (windTail r b hr p hF.2).trans hpRay
  have hq' := (windTail r c hr q hq).trans hqRay
  change ENNReal.ofReal β*((∑' k : ℕ,p (b+r*k+(r-1))/ENNReal.ofReal h)+
    (∑' k : ℕ,q (c+r*k+(r-1))/ENNReal.ofReal h)) ≤ ∑' z : ℤ, f z
  rw [mul_add,←hScale,←hScale,integer_split]
  exact add_le_add hp hq'

end SKCold.Winding
end

#print axioms SKCold.Winding.twoRayTerminalBlocks
