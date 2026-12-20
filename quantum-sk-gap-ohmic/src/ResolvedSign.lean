module
public import SlowChannel


/-! Defect -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

def defect6 (σ : Measure ℝ) (z : ℂ) := ∫ w, ((w:ℂ)^2+z)⁻¹ ∂σ
theorem defectI6 [IsFiniteMeasure σ] (h : 0 < z.re) :
    Integrable (fun w : ℝ => ((w:ℂ)^2+z^2)⁻¹) σ := by
  apply (integrable_const (z.re*‖z‖)⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with w
  rw [norm_inv]
  exact inv_anti₀ (mul_pos h (rn6 h)) (rden6 h w)

theorem defectId6 [IsFiniteMeasure σ] (h : 0 < z.re) :
    mass σ - cs σ (z^2) = z^2 * defect6 σ (z^2) := by
  rw [defect6,←integral_const_mul,mass,← integral_complex_ofReal]
  change (∫ _w, ((1:ℝ):ℂ) ∂σ) - (∫ w, rk6 (z^2) w ∂σ) = _
  rw [← integral_sub (integrable_const _) (ri6 h)]
  apply integral_congr_ae
  filter_upwards with w
  rw [Complex.ofReal_one,rk6]
  have := rne6 h w
  field_simp;ring

theorem defectSign6 [IsFiniteMeasure σ] (h : 0 < z.im) : (defect6 σ z).im ≤ 0 := by
  obtain ⟨t,b,_,rfl⟩ := root6 h
  rw [defect6,←imInt6 (defectI6 b)]
  apply integral_nonpos
  intro w
  change (((w:ℂ)^2+t^2)⁻¹).im ≤ 0
  rw [Complex.inv_im,←Complex.ofReal_pow,Complex.add_im,Complex.ofReal_im,zero_add]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem rot6 [IsFiniteMeasure σ] (h : 0 < z.im) :
    z.im * ‖cs σ z‖^2 ≤ mass σ * (z*cs σ z).im := by
  obtain ⟨t,b,_,rfl⟩ := root6 h
  have a : (-Complex.I * t^2).re = (t^2).im := by simp
  have c := csRe6 (σ:=σ) b (c:=-Complex.I*t^2) (by rw [a];exact h.le)
    (by rw [mul_assoc,Complex.mul_conj,Complex.mul_re];simp only [Complex.neg_re,Complex.I_re,Complex.ofReal_im,neg_zero,zero_mul,mul_zero,sub_self,le_refl])
  rw [a,mul_assoc,show ∀ x : ℂ, (-Complex.I*x).re = x.im by intro x;simp] at c
  exact c

theorem rotGain6 {a u χ : ℝ} {S : ℂ} (p : 0 ≤ a) (n : 0 ≤ u) (h : 0 < z.im)
    (b : z.im * ‖S‖^2 ≤ χ * (z*S).im) (q : 0 ≤ χ) (e : χ = 0 → S = 0) :
    0 ≤ (z*S*conj (1+a*(χ-S)*u)).im := by
  have y : 0 ≤ (z*S).im := by
    rcases q.eq_or_lt with l|l
    · rw [e l.symm];simp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg h.le (sq_nonneg _)).trans b) l
  have j : z*S*conj (1+a*(χ-S)*u) = z*S + (a:ℂ)*u*(χ*(z*S)-z*(S*conj S)) := by
    simp only [map_add,map_sub,map_mul,map_one,Complex.conj_ofReal]
    ring
  rw [j,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,
    Complex.add_im,Complex.mul_im (↑(a*u)),Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,
    Complex.mul_im (↑χ),Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im z (↑(‖S‖^2)),Complex.ofReal_im,
    Complex.ofReal_re]
  simp only [mul_zero,zero_mul,add_zero,zero_add]
  exact add_nonneg y (mul_nonneg (mul_nonneg p n) (sub_nonneg.mpr b))

end Marked
end
end

/-! Mod -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
open scoped ComplexConjugate
variable {u k a p : ℝ} {F S b D M P z : ℂ}
def factor6 (a u : ℝ) (d : ℂ) : ℂ := 1+a*d*u
def mod6 (a u : ℝ) (z d F : ℂ) :=
  ((u:ℂ)*factor6 a u d - factor6 a u d ^ 2 * F)/z

theorem modId6 (n : z ≠ 0) (e : (k:ℂ)*p = u) (d : (p:ℂ)-P = z*D)
    (q : F*(1-a*S*P) = P) (l : b = k-a*S*u)
    (y : M = ((u:ℂ)*b-b^2*F)/z) :
    M*(1-a*S*P) = k*b*D ∧ M = (k:ℂ)*b*(1+a*S*F)*D := by
  have m : M*(1-a*S*P) = k*b*D := by
    rw [y,l,div_mul_eq_mul_div,div_eq_iff n]
    linear_combination -((k:ℂ)-a*S*u)^2*q + (k-a*S*u)*((k:ℂ)*d-e)
  refine ⟨m,?_⟩
  have t : (1-a*S*P)*(1+a*S*F) = 1 := by linear_combination a*S*q
  linear_combination (1+a*S*F)*m-M*t

theorem signDiv6 {W C : ℂ} (r : 0 < k) (h : D.im ≤ 0) (j : 0 ≤ W.im)
    (e : C + W * D * C = k * D) : C.im ≤ 0 := by
  by_cases n : D = 0
  · simp [n] at e; simp [e]
  have a := congrArg Complex.im (congrArg (fun x => x * conj D * conj C) e)
  have y : W*D*C*conj D*conj C = W * (D*conj D) * (C*conj C) := by ring
  have t : (k:ℂ)*D*conj D*conj C = (k:ℂ)*conj C*(D*conj D) := by ring
  have u : C*conj D*conj C = conj D*(C*conj C) := by ring
  change ((C + W * D * C)*conj D*conj C).im = ((k:ℂ)*D*conj D*conj C).im at a
  rw [add_mul,add_mul,u,y,t,Complex.mul_conj,Complex.mul_conj] at a
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_im,mul_zero,zero_mul,add_zero,zero_add] at a
  exact le_of_not_gt fun v => by
    have r1 := Complex.normSq_nonneg C
    have r2 := Complex.normSq_pos.mpr n
    nlinarith only [a,mul_nonneg (neg_nonneg.mpr h) r1,
      mul_nonneg (mul_nonneg j r2.le) r1,mul_pos (mul_pos r v) r2]

end Marked
end
end

/-! Mod2 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
open scoped ComplexConjugate
variable {u k a p : ℝ} {F S b D M P z : ℂ}

theorem modSign6 (n : z ≠ 0) (e : (k:ℂ)*p = u) (d : (p:ℂ)-P = z*D)
    (q : F*(1-a*S*P) = P) (l : b = k-a*S*u)
    (y : M = ((u:ℂ)*b-b^2*F)/z) (h : D.im ≤ 0) (j : 0 ≤ (z*S*conj b).im)
    (a0 : 0 ≤ a) (k0 : 0 < k) (s : S.im < 0) : M.im ≤ 0 := by
  have m := (modId6 n e d q l y).1
  have bn : b ≠ 0 := by
    intro f
    have t := congrArg Complex.im (l.symm.trans f)
    have r := congrArg Complex.re (l.symm.trans f)
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,
      Complex.sub_re,Complex.zero_im,Complex.zero_re,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at t r
    have u0 : a*u = 0 := (mul_eq_zero.mp (show a*u*S.im = 0 by linarith)).resolve_right s.ne
    nlinarith [congrArg (· * S.re) u0]
  apply signDiv6 (W:=((a:ℂ)*k*(z*S))/b) (sq_pos_of_pos k0) h
  · rw [Complex.div_im,←sub_div,←Complex.ofReal_mul]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im] at j
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
    linarith only [mul_nonneg (mul_nonneg a0 k0.le) j]
  rw [Complex.ofReal_pow]
  field_simp
  have l' : b = (k:ℂ)*(1-a*S*P)-a*S*k*z*D := by linear_combination l+a*S*(e-(k:ℂ)*d)
  linear_combination (k:ℂ)*m + M*l'

end Marked
end
end

/-! Mod3 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H}
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)

def delta6 (μ : Measure ℝ) (z : ℂ) := (chi6 μ : ℂ)-Passive.response μ z
def modified6 (μ : Measure ℝ) (α : ℝ) (G : H → ℝ → ℝ) (γ : H → Measure ℝ)
    (z : ℂ) (i : H) := mod6 α (susc G i) z (delta6 μ z) (cond6 γ z i)

theorem gainId6 (a χ u : ℝ) (S : ℂ) :
    factor6 a u (χ-S) = (gain6 a χ u:ℂ) - a*S*u := by
  unfold factor6 gain6;push_cast;ring

theorem chiNN6 (μ : Measure ℝ) : 0 ≤ chi6 μ := integral_nonneg (line_nn μ)
include d
theorem statData6 : IsFiniteMeasure (stat6 μ) ∧ mass (stat6 μ) = chi6 μ :=
  ⟨(stat6axis d.a.positive d.st.time).1,(stat6axis d.a.positive d.st.time).2.1⟩
omit [IsFiniteMeasure μ] in
theorem gainPos6 (i : H) : 0 < gain6 α (chi6 μ) (susc G i) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg d.bath.ha (chiNN6 μ)) (gNN6 d i))
theorem rotS6 (i : H) (z : ℂ) (h : 0 < z.im) :
    0 ≤ (z*Passive.response μ z*(starRingEnd ℂ) (factor6 α (susc G i) (delta6 μ z))).im := by
  obtain ⟨fin,r⟩ := statData6 d
  unfold delta6 factor6
  rw [←stat6complex d.a.positive,←r]
  apply rotGain6 d.bath.ha (gNN6 d i) h (rot6 h) (massNN6 _)
  intro y
  rw [mass6,measureReal_def,ENNReal.toReal_eq_zero_iff] at y
  rw [Measure.measure_univ_eq_zero.mp (y.resolve_right (measure_ne_top _ _))]
  simp [cs]

include g l
theorem modFormula6 (i : H) (z : ℂ) (h : 0 < z.im) :
    (modified6 μ α G γ z i).im ≤ 0 ∧
    modified6 μ α G γ z i = gain6 α (chi6 μ) (susc G i) *
      factor6 α (susc G i) (delta6 μ z) *
      (1+α*Passive.response μ z*cond6 γ z i)*defect6 (τ i) z := by
  obtain ⟨t,v,_,rfl⟩ := root6 h
  have n : t^2 ≠ 0 := by intro e;rw [e] at h;simp at h
  have e : (gain6 α (chi6 μ) (susc G i):ℂ) * (mass (τ i):ℂ) = (susc G i : ℂ) := by
    rw [l.static,←Complex.ofReal_mul,mul_div_cancel₀ _ (gainPos6 d i).ne']
  have j := defectId6 (σ:=τ i) v
  have m := dyson6 d g l.rem i t v
  have b := gainId6 α (chi6 μ) (susc G i) (Passive.response μ (t^2))
  exact ⟨modSign6 n e j m b rfl (defectSign6 h) (rotS6 d i _ h) d.bath.ha (gainPos6 d i)
    (strict_sign d.a h),(modId6 n e j m b rfl).2⟩

end Marked
end
end


#check Marked.defectI6
#print axioms Marked.defectI6
#check Marked.defectId6
#print axioms Marked.defectId6
#check Marked.defectSign6
#print axioms Marked.defectSign6
#check Marked.rot6
#print axioms Marked.rot6
#check Marked.rotGain6
#print axioms Marked.rotGain6
#check Marked.modId6
#print axioms Marked.modId6
#check Marked.signDiv6
#print axioms Marked.signDiv6
#check Marked.modSign6
#print axioms Marked.modSign6
#check Marked.gainId6
#print axioms Marked.gainId6
#check Marked.chiNN6
#print axioms Marked.chiNN6
#check Marked.statData6
#print axioms Marked.statData6
#check Marked.gainPos6
#print axioms Marked.gainPos6
#check Marked.rotS6
#print axioms Marked.rotS6
#check Marked.modFormula6
#print axioms Marked.modFormula6
