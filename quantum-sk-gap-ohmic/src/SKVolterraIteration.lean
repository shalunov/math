module

public import SKStrongDysonBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped Nat Topology

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def volterraApply (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (f : ℝ→E) (t : ℝ) : E :=
  ∫ s in 0..t, D (t-s) (B (f s))

def volterraIterate (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (f : ℝ→E) : ℕ→ℝ→E
  | 0 => f
  | n+1 => volterraApply D B (volterraIterate D B f n)

theorem volterraIterate_bare (D : ℝ→E→L[ℝ] E) (B : E→L[ℝ] E) (x : E) (n : ℕ) :
    volterraIterate D B (fun s => D s x) n = dysonWord D B x n := by
  induction n with
  | zero => rfl
  | succ n hn => rw [volterraIterate,hn]; rfl

theorem volterraApply_continuous {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {f : ℝ→E}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hB : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤C) (hf : Continuous f) :
    Continuous (volterraApply D B f) := by
  unfold volterraApply
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C,hC⟩ := hB (p.1-p.2)
  have hq : Continuous (fun y : ℝ×ℝ => y.1-y.2) := continuous_fst.sub continuous_snd
  exact strong_eval_tendsto (hq.continuousAt.eventually hC)
    (fun y => ((hD y).comp hq).continuousAt) ((B.continuous.comp (hf.comp continuous_snd)).continuousAt)

theorem volterraIterate_continuous {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {f : ℝ→E}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hB : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤C) (hf : Continuous f) (n : ℕ) :
    Continuous (volterraIterate D B f n) := by
  induction n with
  | zero => exact hf
  | succ n hn => exact volterraApply_continuous hD hB hn

theorem volterra_integrand_continuous {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {f : ℝ→E}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hB : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤C) (hf : Continuous f) (t : ℝ) :
    Continuous (fun s => D (t-s) (B (f s))) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨C,hC⟩ := hB (t-s)
  have hq : Continuous (fun y : ℝ => t-y) := continuous_const.sub continuous_id
  exact strong_eval_tendsto (hq.continuousAt.eventually hC)
    (fun y => ((hD y).comp hq).continuousAt) ((B.continuous.comp hf).continuousAt)

theorem volterraIterate_le {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {f : ℝ→E} {R C β : ℝ}
    (hf : ∀s∈Icc 0 β, ‖f s‖≤Real.exp (C*s)*R)
    (hD : ∀ s ∈ Icc 0 β, ‖D s‖≤Real.exp (C*s))
    (hI : ∀ n s, s∈Icc 0 β →
      IntervalIntegrable (fun a => D (s-a) (B (volterraIterate D B f n a))) volume 0 s)
    (n : ℕ) (t : ℝ) (ht : t∈Icc 0 β) :
    ‖volterraIterate D B f n t‖ ≤ Real.exp (C*t)*R*((‖B‖*t)^n/(n.factorial:ℝ)) := by
  induction n generalizing t with
  | zero =>
      simpa only [volterraIterate,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using hf t ht
  | succ n ihn =>
      let K := Real.exp (C*t)*R*‖B‖^(n+1)/(n.factorial:ℝ)
      have hP (s : ℝ) (hs : s∈Icc 0 t) :
          ‖D (t-s) (B (volterraIterate D B f n s))‖ ≤ K*s^n := by
        have hts : t-s∈Icc 0 β := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1,ht.2]⟩
        have hsβ : s∈Icc 0 β := ⟨hs.1,hs.2.trans ht.2⟩
        have hL := (B.le_opNorm (volterraIterate D B f n s)).trans
          (mul_le_mul_of_nonneg_left (ihn s hsβ) (norm_nonneg B))
        calc
          _ ≤ ‖D (t-s)‖*‖B (volterraIterate D B f n s)‖ := (D (t-s)).le_opNorm _
          _ ≤ Real.exp (C*(t-s))*(‖B‖*(Real.exp (C*s)*R*((‖B‖*s)^n/(n.factorial:ℝ)))) :=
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
                  (R * (‖B‖*‖B‖^n*s^n/(n.factorial:ℝ))) := by ring
              _ = _ := by rw [he]; ring
      have hpow : IntervalIntegrable (fun s : ℝ => K*s^n) volume 0 t :=
        (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
      calc
        _ = ‖∫ s in 0..t, D (t-s) (B (volterraIterate D B f n s))‖ := rfl
        _ ≤ ∫ s in 0..t, ‖D (t-s) (B (volterraIterate D B f n s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in 0..t, K*s^n :=
          intervalIntegral.integral_mono_on ht.1 (hI n t ht).norm hpow hP
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
            Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
          unfold K
          field_simp [show (n.factorial:ℝ) ≠ 0 by positivity, show (n:ℝ)+1 ≠ 0 by positivity]


#print axioms volterraIterate_continuous
#print axioms volterraIterate_le
end SK.PhysicalRenewal.Mehl
