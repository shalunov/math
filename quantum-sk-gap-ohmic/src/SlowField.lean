module
public import SlowRepresentation


/-! Field -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

def rk6 (z : ℂ) (w : ℝ) := (w:ℂ)^2 / ((w:ℂ)^2+z)

theorem den6 (z : ℂ) (w : ℝ) :
    z.re*(w^2+‖z‖^2) ≤ ‖z‖ * ‖(w:ℂ)^2+z^2‖ := by
  have j := Complex.re_le_norm ((conj z)*((w:ℂ)^2+z^2))
  rw [norm_mul,Complex.norm_conj] at j
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] at j
  simp only [sq];linarith only [j]

theorem rk6real (w : ℝ) 
    (j : 0 ≤ (c * conj z).re) :
    c.re * ‖rk6 z w‖^2 ≤ (c * rk6 z w).re := by
  unfold rk6
  rw [← mul_div_assoc,←Complex.normSq_eq_norm_sq,Complex.normSq_div,← mul_div_assoc,
    Complex.div_re,←add_div]
  apply div_le_div_of_nonneg_right _ (Complex.normSq_nonneg _)
  simp only [← Complex.ofReal_pow,Complex.normSq_ofReal,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at j
  nlinarith only [mul_nonneg (sq_nonneg w) j]

theorem rk6dual (w : ℝ) (h : 0 < z.re) (n : (w:ℂ)^2+z^2 ≠ 0) :
    (conj z * rk6 (z^2) w).re ≤ z.re := by
  unfold rk6
  rw [← mul_div_assoc,Complex.div_re,← add_div,div_le_iff₀ (Complex.normSq_pos.mpr n)]
  simp only [Complex.normSq_apply,←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im,show z^2 = z*z by ring]
  have q : 0 ≤ z.re*(z.re^2+z.im^2)*(w^2+(z.re^2+z.im^2)) := by positivity
  linarith only [q]

end Marked
end
end

/-! Field2 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

theorem rn6 (h : 0 < z.re) : 0 < ‖z‖ := h.trans_le (Complex.re_le_norm _)
theorem rden6 (h : 0 < z.re) (w : ℝ) :
    z.re * ‖z‖ ≤ ‖(w:ℂ)^2+z^2‖ := by
  apply le_of_mul_le_mul_left _ (rn6 h)
  nlinarith only [den6 z w,mul_nonneg h.le (sq_nonneg w)]

theorem rne6 (h : 0 < z.re) (w : ℝ) : (w:ℂ)^2+z^2 ≠ 0 :=
  norm_pos_iff.mp ((mul_pos h (rn6 h)).trans_le (rden6 h w))

theorem rb6 (h : 0 < z.re) (w : ℝ) : ‖rk6 (z^2) w‖ ≤ ‖z‖/z.re := by
  rw [rk6,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    div_le_div_iff₀ (norm_pos_iff.mpr (rne6 h w)) h]
  nlinarith only [den6 z w,mul_nonneg h.le (sq_nonneg ‖z‖)]

theorem ri6 [IsFiniteMeasure σ] (h : 0 < z.re) : Integrable (rk6 (z^2)) σ :=
  (integrable_const _).mono' (Measurable.aestronglyMeasurable (by unfold rk6;fun_prop))
    (ae_of_all _ (rb6 h))

theorem mass6 (σ : Measure ℝ) : mass σ = σ.real univ := by simp [mass]
theorem csBound6 [IsFiniteMeasure σ] (h : 0 < z.re) :
    ‖cs σ (z^2)‖ ≤ mass σ * (‖z‖/z.re) := by
  rw [mass6,mul_comm]
  exact norm_integral_le_of_norm_le_const (μ:=σ) (ae_of_all _ (rb6 h))

theorem reInt6 {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f : X → ℂ}
    (i : Integrable f ρ) : ∫ x, (f x).re ∂ρ = (∫ x, f x ∂ρ).re := integral_re i
theorem imInt6 {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f : X → ℂ}
    (i : Integrable f ρ) : ∫ x, (f x).im ∂ρ = (∫ x, f x ∂ρ).im := integral_im i

theorem massJensen6 [IsFiniteMeasure σ] {f : ℝ → ℂ} {M : ℝ} (i : Integrable f σ)
    (b : ∀ w, ‖f w‖ ≤ M) :
    ‖∫ x, f x ∂σ‖^2 ≤ mass σ * (∫ x, ‖f x‖^2 ∂σ) := by
  let v := ∫ x, ‖f x‖ ∂σ
  have p := norm_integral_le_integral_norm (μ:=σ) f
  have o : ‖∫ x, f x ∂σ‖^2 ≤ v^2 := by unfold v;gcongr
  have j : Integrable (fun x => ‖f x‖^2) σ := (integrable_const (M^2)).mono'
    ((i.norm.aemeasurable.pow_const _).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (b x) _)
  by_cases k : mass σ = 0
  · rw [k,zero_mul]
    have g := norm_integral_le_of_norm_le_const (μ:=σ) (ae_of_all _ b)
    rw [←mass6,k,mul_zero] at g
    rw [le_antisymm g (norm_nonneg _),zero_pow (by decide)]
  apply o.trans
  have h0 : 0 < mass σ := lt_of_le_of_ne (massNN6 _) (Ne.symm k)
  have t : 0 ≤ ∫ x, (mass σ * ‖f x‖ - v)^2 ∂σ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [sub_sq,mul_pow] at t
  simp_rw [show ∀ x, 2 * (mass σ * ‖f x‖) * v = (2 * mass σ * v) * ‖f x‖ by intro x;ring] at t
  rw [integral_add (f:=fun x => mass σ ^ 2 * ‖f x‖ ^ 2 - 2 * mass σ * v * ‖f x‖) ((j.const_mul _).sub (i.norm.const_mul _)) (integrable_const _),
    integral_sub (j.const_mul _) (i.norm.const_mul _),integral_const_mul,
    integral_const_mul,integral_const,smul_eq_mul,←mass6] at t
  apply le_of_mul_le_mul_left _ h0
  unfold v at *
  linarith only [t]

end Marked
end
end

/-! Field3 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

theorem csRe6 [IsFiniteMeasure σ] (h : 0 < z.re) (a : 0 ≤ c.re) (j : 0 ≤ (c*conj (z^2)).re) :
    c.re * ‖cs σ (z^2)‖^2 ≤ mass σ * (c * cs σ (z^2)).re := by
  have i := ri6 (σ:=σ) h
  have k := massJensen6 i (rb6 h)
  have t : Integrable (fun x => ‖rk6 (z^2) x‖^2) σ :=
    (integrable_const ((‖z‖/z.re)^2)).mono' ((i.norm.aemeasurable.pow_const _).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]
                               exact pow_le_pow_left₀ (norm_nonneg _) (rb6 h x) _)
  have b := integral_mono (t.const_mul c.re) (i.const_mul c).re (fun w => rk6real w j)
  change (∫ w, c.re * ‖rk6 (z^2) w‖^2 ∂σ) ≤ ∫ w, (c * rk6 (z^2) w).re ∂σ at b
  rw [reInt6 (i.const_mul c),integral_const_mul,integral_const_mul] at b
  exact (mul_le_mul_of_nonneg_left k a).trans (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left b (massNN6 _))

theorem csDual6 [IsFiniteMeasure σ] (h : 0 < z.re) :
    (conj z * cs σ (z^2)).re ≤ z.re * mass σ := by
  have i := ri6 (σ:=σ) h
  have v : (∫ w, (conj z * rk6 (z^2) w).re ∂σ) ≤ ∫ _w, z.re ∂σ :=
    integral_mono (i.const_mul _).re (integrable_const _) (fun w => rk6dual w h (rne6 h w))
  rw [reInt6 (i.const_mul _),integral_const_mul, integral_const,smul_eq_mul,←mass6,mul_comm (mass σ)] at v
  exact v

theorem pass6 [IsFiniteMeasure σ] [IsFiniteMeasure τ] (h : 0 < z.re)
    (m : mass σ * mass τ < 1) :
    let p := cs σ (z^2)
    let n := cs τ (z^2)
    1-p*n ≠ 0 ∧ 0 ≤ (z*p/(1-p*n)).re := by
  intro p n
  have j : 0 ≤ (z * conj (z^2)).re := by
    simp only [sq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    nlinarith [mul_nonneg h.le (sq_nonneg z.im),mul_nonneg h.le (sq_nonneg z.re)]
  have t := csRe6 (σ:=σ) h h.le j
  have v := csDual6 (σ:=τ) h
  by_cases o : p = 0
  · simp [o]
  have u : 0 < ‖p‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr o)
  have b : 0 < mass σ := by
    rcases (massNN6 σ).eq_or_lt with q|q
    · rw [←q,zero_mul] at t; exact ((mul_pos h u).not_ge t).elim
    exact q
  have e : 0 < (z*p*conj (1-p*n)).re := by
    have w : (z*p*conj (1-p*n)).re = (z*p).re - ‖p‖^2*(conj z*n).re := by
      rw [map_sub,map_one,map_mul,show z*p*(1-conj p*conj n) =
        z*p-(p*conj p)*conj (conj z*n) by rw [map_mul,starRingEnd_self_apply];ring,
        Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rw [Complex.sub_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]
    rw [w,sub_pos]
    apply lt_of_mul_lt_mul_left _ b.le
    calc
      _ ≤ mass σ * (‖p‖^2*(z.re * mass τ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left v u.le) b.le
      _ < z.re * ‖p‖^2 := by nlinarith only [mul_lt_mul_of_pos_right m (mul_pos h u)]
      _ ≤ _ := t
  have g : 1-p*n ≠ 0 := by intro eq;rw [eq] at e;simp at e
  refine ⟨g,?_⟩
  rw [Complex.div_re,←add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] at e
  exact e.le

end Marked
end
end


#check Marked.den6
#print axioms Marked.den6
#check Marked.rk6real
#print axioms Marked.rk6real
#check Marked.rk6dual
#print axioms Marked.rk6dual
#check Marked.rn6
#print axioms Marked.rn6
#check Marked.rden6
#print axioms Marked.rden6
#check Marked.rne6
#print axioms Marked.rne6
#check Marked.rb6
#print axioms Marked.rb6
#check Marked.ri6
#print axioms Marked.ri6
#check Marked.mass6
#print axioms Marked.mass6
#check Marked.csBound6
#print axioms Marked.csBound6
#check Marked.reInt6
#print axioms Marked.reInt6
#check Marked.imInt6
#print axioms Marked.imInt6
#check Marked.massJensen6
#print axioms Marked.massJensen6
#check Marked.csRe6
#print axioms Marked.csRe6
#check Marked.csDual6
#print axioms Marked.csDual6
#check Marked.pass6
#print axioms Marked.pass6
