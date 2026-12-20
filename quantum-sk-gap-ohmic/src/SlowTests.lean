module
public import SlowPhysical


/-! Tests -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (γ i)] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {f g : ℝ → ℝ} {U : ℝ}

def co6 (w : ℝ) := 1/(1+w^2)
def test6 (σ : Measure ℝ) (f : ℝ → ℝ) := ∫ w, f (co6 w) ∂σ
def av6 (ν : Measure H) (γ : H → Measure ℝ) (σ : Measure ℝ) (f : ℝ → ℝ) :=
  Measurable (fun i => test6 (γ i) f) ∧ (∫ i, test6 (γ i) f ∂ν) = test6 σ f

theorem coRange6 (w : ℝ) : co6 w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold co6;positivity,div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem coCont6 : Continuous co6 := by unfold co6;fun_prop (disch:=intro x;positivity)

theorem testI6 (σ : Measure ℝ) [IsFiniteMeasure σ] (h : Continuous f) :
    Integrable (fun w => f (co6 w)) σ := by
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn (s:=Set.Icc (0:ℝ) 1))
  exact (integrable_const C).mono' (h.comp coCont6).aestronglyMeasurable
    (ae_of_all _ fun w => b _ (coRange6 w))

theorem testB6 (σ : Measure ℝ) [IsFiniteMeasure σ] {C : ℝ}
    (b : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖f x‖ ≤ C) : ‖test6 σ f‖ ≤ C * mass σ := by
  rw [mass6]
  exact norm_integral_le_of_norm_le_const (μ:=σ) (ae_of_all _ fun w => b _ (coRange6 w))

theorem aveTestI6 (a : ∀ i, mass (γ i) ≤ U) (h : Continuous f)
    (v : Measurable (fun i => test6 (γ i) f)) : Integrable (fun i => test6 (γ i) f) ν := by
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn (s:=Set.Icc (0:ℝ) 1))
  have c : 0 ≤ C := (norm_nonneg _).trans (b _ (coRange6 0))
  exact (integrable_const (C*U)).mono' v.aestronglyMeasurable
    (ae_of_all _ fun i => (testB6 _ b).trans (mul_le_mul_of_nonneg_left (a i) c))

theorem testLin6 (σ : Measure ℝ) [IsFiniteMeasure σ] (h : Continuous f) (l : Continuous g)
    (x y : ℝ) : test6 σ (fun w => x*f w+y*g w) = x*test6 σ f+y*test6 σ g := by
  unfold test6
  rw [integral_add ((testI6 σ h).const_mul _) ((testI6 σ l).const_mul _),integral_const_mul,integral_const_mul]

theorem avLin6 (a : ∀ i, mass (γ i) ≤ U) (h : Continuous f) (l : Continuous g)
    (p : av6 ν γ σ f) (q : av6 ν γ σ g) (x y : ℝ) :
    av6 ν γ σ (fun w => x*f w+y*g w) := by
  unfold av6
  simp_rw [testLin6 _ h l]
  refine ⟨(measurable_const.mul p.1).add (measurable_const.mul q.1),?_⟩
  rw [integral_add ((aveTestI6 a h p.1).const_mul _) ((aveTestI6 a l q.1).const_mul _),
    integral_const_mul,integral_const_mul,p.2,q.2]

end Marked
end
end

/-! Close -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (γ i)] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {f g : ℝ → ℝ} {U : ℝ}

theorem avClose6 (a : ∀ i, mass (γ i) ≤ U) (hf : Continuous f)
    (ap : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, Continuous g ∧ av6 ν γ σ g ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, |f x-g x| ≤ δ) : av6 ν γ σ f := by
  let r (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have p (n) : 0 < r n := by unfold r;positivity
  choose F h v e using fun n => ap (r n) (p n)
  have u (q : Measure ℝ) [IsFiniteMeasure q] (n) :
      ‖test6 q (F n)-test6 q f‖ ≤ r n * mass q := by
    unfold test6
    rw [←integral_sub (testI6 _ (h n)) (testI6 _ hf),mass6]
    exact norm_integral_le_of_norm_le_const (μ:=q)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_sub_comm];exact e n _ (coRange6 w))
  have t (q : Measure ℝ) [IsFiniteMeasure q] :
      Tendsto (fun n => test6 q (F n)) atTop (𝓝 (test6 q f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (u q)
    simpa [r] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const (mass q))
  have m := measurable_of_tendsto_metrizable (f:=fun n i => test6 (γ i) (F n))
    (fun n => (v n).1) (tendsto_pi_nhds.mpr (fun i => t (γ i)))
  refine ⟨m,?_⟩
  apply tendsto_nhds_unique _ (t σ)
  have j : Tendsto (fun n => ∫ i, test6 (γ i) (F n) ∂ν) atTop (𝓝 (∫ i, test6 (γ i) f ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => r n * U)
    · intro n
      rw [←integral_sub (aveTestI6 a (h n) (v n).1) (aveTestI6 a hf m)]
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun i => test6 (γ i) (F n) - test6 (γ i) f) (ae_of_all _ fun i =>
        (u (γ i) n).trans (mul_le_mul_of_nonneg_left (a i) (p n).le))
    simpa [r] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const U)
  exact j.congr fun n => (v n).2

end Marked
end
end

/-! Approx -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (γ i)] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {f g : ℝ → ℝ} {U : ℝ}
theorem avRes6 (a : ∀ i, mass (γ i) ≤ U) (base : ∀ r : ℝ, 0 ≤ r → av6 ν γ σ (Passive.resolvent 0 r))
    (n : ℕ) : ∀ r : ℝ, 0 ≤ r → av6 ν γ σ (Passive.resolvent n r) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have step : ∀ r : ℝ, 0 < r → av6 ν γ σ (Passive.resolvent (n+1) r) := by
      intro r hr
      have he : Passive.resolvent (n+1) r =
          fun x => (1/r)*Passive.resolvent n 0 x + (-(1/r))*Passive.resolvent n r x := by
        funext x
        have : 0 ≤ max x 0 := le_max_right _ _
        have h : 0 < 1+r*max x 0 := by positivity
        simp only [Passive.resolvent,zero_mul,add_zero,div_one,pow_succ]
        field_simp
        ring
      rw [he]
      exact avLin6 a (continuous_res n le_rfl) (continuous_res n hr.le)
        (ih 0 le_rfl) (ih r hr.le) _ _
    intro r hr
    rcases hr.eq_or_lt with e | e
    · subst r
      apply avClose6 a (continuous_res _ le_rfl)
      intro δ hδ
      refine ⟨_,continuous_res _ hδ.le,step δ hδ,?_⟩
      intro x hx
      obtain ⟨h0,h1⟩ := hx
      simp only [Passive.resolvent,max_eq_left h0,zero_mul,add_zero,div_one]
      have p : 0 < 1+δ*x := by positivity
      rw [show x^(n+1)-x^(n+1)/(1+δ*x)=δ*x^(n+2)/(1+δ*x) by
        rw [pow_succ _ (n+1)]; field_simp; ring, abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ p).mpr
      exact mul_le_mul_of_nonneg_left ((pow_le_one₀ h0 h1).trans
        (le_add_of_nonneg_right (by positivity))) hδ.le
    · exact step r e

theorem avAll6 (a : ∀ i, mass (γ i) ≤ U) (base : ∀ r : ℝ, 0 ≤ r → av6 ν γ σ (Passive.resolvent 0 r))
    (hf : Continuous f) : av6 ν γ σ f := by
  have one : av6 ν γ σ (fun _ => 1) := by rw [show (fun _ : ℝ => (1:ℝ)) = Passive.resolvent 0 0 by funext; simp [Passive.resolvent]]; exact base 0 le_rfl
  have pol : ∀ p : Polynomial ℝ, av6 ν γ σ (fun x => p.eval (max x 0)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simpa [Polynomial.eval_add] using avLin6 a
        (show Continuous (fun x => p.eval (max x 0)) by fun_prop)
        (show Continuous (fun x => q.eval (max x 0)) by fun_prop) ih jh 1 1
    | monomial n c =>
      simpa [Polynomial.eval_monomial,show Passive.resolvent n 0 = fun x => (max x 0)^n by funext; simp [Passive.resolvent]] using avLin6 a
        (continuous_res n le_rfl) continuous_const (avRes6 a base n 0 le_rfl) one c 0
  apply avClose6 a hf
  intro δ hδ
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  refine ⟨_,?_,pol p,?_⟩
  · fun_prop
  intro x hx
  rw [max_eq_left hx.1, abs_sub_comm]
  exact (hp x hx).le


end Marked
end
end


#check Marked.coRange6
#print axioms Marked.coRange6
#check Marked.coCont6
#print axioms Marked.coCont6
#check Marked.testI6
#print axioms Marked.testI6
#check Marked.testB6
#print axioms Marked.testB6
#check Marked.aveTestI6
#print axioms Marked.aveTestI6
#check Marked.testLin6
#print axioms Marked.testLin6
#check Marked.avLin6
#print axioms Marked.avLin6
#check Marked.avClose6
#print axioms Marked.avClose6
#check Marked.avRes6
#print axioms Marked.avRes6
#check Marked.avAll6
#print axioms Marked.avAll6
