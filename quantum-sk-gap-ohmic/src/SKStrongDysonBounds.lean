module

public import SKStrongDuhamelCalculus
public import SKMehlerTraceCalendar

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped Nat

namespace SK.PhysicalRenewal.Mehl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated actual ordered bounded perturbation words, on the strong
operator orbit of one fixed state; no factorial approximation. -/
def dysonWord (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (x : E) : ℕ→ℝ→E
  | 0,t => D t x
  | n+1,t => ∫ s in 0..t, D (t-s) (B (dysonWord D B x n s))

theorem dysonWord_le {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {x : E} {C β : ℝ}
    (hD : ∀ s ∈ Icc 0 β, ‖D s‖≤Real.exp (C*s))
    (hI : ∀ n s, s∈Icc 0 β →
      IntervalIntegrable (fun a => D (s-a) (B (dysonWord D B x n a))) volume 0 s)
    (n : ℕ) (t : ℝ) (ht : t∈Icc 0 β) :
    ‖dysonWord D B x n t‖ ≤ Real.exp (C*t)*‖x‖*((‖B‖*t)^n/(n.factorial:ℝ)) := by
  induction n generalizing t with
  | zero =>
      simpa only [dysonWord,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using
        (D t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hD t ht) (norm_nonneg x))
  | succ n ihn =>
      let K := Real.exp (C*t)*‖x‖*‖B‖^(n+1)/(n.factorial:ℝ)
      have hK : 0≤K := by unfold K; positivity
      have hP (s : ℝ) (hs : s∈Icc 0 t) :
          ‖D (t-s) (B (dysonWord D B x n s))‖ ≤ K*s^n := by
        have hts : t-s∈Icc 0 β := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1,ht.2]⟩
        have hsβ : s∈Icc 0 β := ⟨hs.1,hs.2.trans ht.2⟩
        have hL := (B.le_opNorm (dysonWord D B x n s)).trans
          (mul_le_mul_of_nonneg_left (ihn s hsβ) (norm_nonneg B))
        calc
          _ ≤ ‖D (t-s)‖*‖B (dysonWord D B x n s)‖ := (D (t-s)).le_opNorm _
          _ ≤ Real.exp (C*(t-s))*(‖B‖*(Real.exp (C*s)*‖x‖*((‖B‖*s)^n/(n.factorial:ℝ)))) :=
            mul_le_mul (hD _ hts) hL (norm_nonneg _) (Real.exp_pos _).le
          _ = _ := by
            unfold K
            rw [mul_pow,pow_succ]
            have he : Real.exp (C*(t-s))*Real.exp (C*s) = Real.exp (C*t) := by
              rw [←Real.exp_add]
              congr 1
              ring
            calc
              _ = (Real.exp (C*(t-s))*Real.exp (C*s)) *
                  (‖x‖ * (‖B‖*‖B‖^n*s^n/(n.factorial:ℝ))) := by ring
              _ = _ := by rw [he]; ring
      have hpow : IntervalIntegrable (fun s : ℝ => K*s^n) volume 0 t :=
        (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
      calc
        _ = ‖∫ s in 0..t, D (t-s) (B (dysonWord D B x n s))‖ := rfl
        _ ≤ ∫ s in 0..t, ‖D (t-s) (B (dysonWord D B x n s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in 0..t, K*s^n :=
          intervalIntegral.integral_mono_on ht.1 (hI n t ht).norm hpow hP
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
            Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
          unfold K
          field_simp [show (n.factorial:ℝ) ≠ 0 by positivity, show (n:ℝ)+1 ≠ 0 by positivity]

/-- The exactly ordered strong perturbation words are absolutely norm
summable under the actual bare growth and per-word integrability. -/
theorem dysonWord_summable_norm {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {x : E} {C β : ℝ}
    (hβ : 0≤β)
    (hD : ∀ s ∈ Icc 0 β, ‖D s‖≤Real.exp (C*s))
    (hI : ∀ n s, s∈Icc 0 β →
      IntervalIntegrable (fun a => D (s-a) (B (dysonWord D B x n a))) volume 0 s) :
    Summable (fun n => ‖dysonWord D B x n β‖) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n => dysonWord_le hD hI n β ⟨hβ,le_rfl⟩)
    ((Real.summable_pow_div_factorial (‖B‖*β)).mul_left (Real.exp (C*β)*‖x‖))

#print axioms dysonWord_le
#print axioms dysonWord_summable_norm

end SK.PhysicalRenewal.Mehl
