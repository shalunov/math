module

public import QuantumTaylorMoments
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
namespace FiniteOrderHelper.QuantumLocal

/-- FiniteOrder §5, lines 424–429: uniform integrated Taylor remainder.
S is the positive-distance part of the observation window; physically
it is (0,β/2]. The x and y inputs are the actual and free correlations.
hPoint and hL1 come from the measured binary entropy and equation (7);
hOutside is the entropy cutoff from the same binary estimate. -/
theorem integrated_taylor_bound {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [IsFiniteMeasure τ] {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : S ⊆ Ioi 0) (x : ℝ × T → ℝ) (y : ℝ → ℝ)
    (hx : Measurable x) (hy : Measurable y) (n : ℕ) (hn : 2≤n)
    (D k K C₁ C₂ : ℝ) (hD : 0≤D) (hk : 0<k) (hpd : ((n:ℝ)+2)*D≤K)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hAbs : ∀ r∈S, ∀ t, |x (r,t)|≤1 ∧ |y r|≤1)
    (hOutside : ∀ r∈S, ∀ t, 16*D < k*r → max |x (r,t)| |y r| ≤ Real.exp (-k*r))
    (hPoint : ∀ r∈S, ∀ t, |x (r,t)-y r| ≤ C₂*(Real.sqrt r*Real.sqrt D+D))
    (hL1 : ∀ r∈S, (∫ t, |x (r,t)-y r| ∂τ) ≤ C₁*r*Real.sqrt D) :
    let p : ℝ := (n:ℝ)+2
    let a : ℝ := k*p/2
    let R (r : ℝ) := ∫ t, x (r,t)^(n+2)-y r^(n+2)-
        ((n:ℝ)+2)*y r^(n+1)*(x (r,t)-y r) ∂τ
    IntegrableOn R S ∧
      |∫ r in S, R r| ≤
        (((n:ℝ)+2)*((n:ℝ)+1)/2*Real.exp (16*K)*C₁*C₂) *
        (D*(Real.sqrt p/a^3+1/(2*Real.sqrt p*a^2)) + D*Real.sqrt D/a^2) := by
  dsimp only
  let p : ℝ := (n:ℝ)+2
  let a : ℝ := k*p/2
  let L : ℝ := ((n:ℝ)+2)*((n:ℝ)+1)/2*Real.exp (16*K)
  let W := fun z : ℝ × T => x z^(n+2)-y z.1^(n+2)-
      ((n:ℝ)+2)*y z.1^(n+1)*(x z-y z.1)
  have hW : Measurable W := by unfold W; fun_prop
  have hR : Measurable (fun r => ∫ t, W (r,t) ∂τ) :=
    hW.stronglyMeasurable.integral_prod_right'.measurable
  have hL : 0≤L := by unfold L; positivity
  apply taylor_moment_control (p:=p) (a:=a) (C:=L*C₁*C₂)
    (by unfold a p; positivity) (by unfold p; positivity) hD (by positivity)
    hS hS0 hR
  intro r hr
  have hr0 : 0≤r := (hS0 hr).le
  let δ := fun t : T => |x (r,t)-y r|
  let C := C₂*(Real.sqrt r*Real.sqrt D+D)
  have hC : 0≤C := by unfold C; positivity
  have hδ (t : T) : δ t ≤ C := hPoint r hr t
  have hδn (t : T) : 0≤δ t := abs_nonneg _
  have hδmeas : Measurable δ :=
    continuous_abs.measurable.comp
      ((hx.comp (measurable_const.prodMk measurable_id)).sub measurable_const)
  have hδI : Integrable δ τ := (integrable_const C).mono' hδmeas.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs,abs_of_nonneg (hδn t)] using hδ t)
  have hδ₂I : Integrable (fun t => (δ t)^2) τ :=
    (integrable_const (C^2)).mono' (hδmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hδn t) (hδ t) 2)
  have hde : (∫ t, (δ t)^2 ∂τ) ≤ C*(∫ t, δ t ∂τ) := by
    rw [← integral_const_mul]
    refine integral_mono hδ₂I (hδI.const_mul C) (fun t => ?_)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hδ t) (hδn t)
  have hDa : (Real.sqrt D)^2=D := Real.sq_sqrt hD
  have hcon : (∫ t, (δ t)^2 ∂τ) ≤ C₁*C₂*(r*Real.sqrt r*D+r*(D*Real.sqrt D)) := by
    have h := hde.trans (mul_le_mul_of_nonneg_left (hL1 r hr) hC)
    dsimp [C] at h
    have hrw : C₂*(Real.sqrt r*Real.sqrt D+D)*(C₁*r*Real.sqrt D) =
        C₁*C₂*(r*Real.sqrt r*D+r*(D*Real.sqrt D)) := by
      calc
        _ = C₁*C₂*(r*Real.sqrt r*(Real.sqrt D)^2+r*(D*Real.sqrt D)) := by ring
        _ = _ := by rw [hDa]
    rwa [hrw] at h
  have hpw (t : T) : |W (r,t)| ≤ L*Real.exp (-(a*r))*(δ t)^2 := by
    have hh := uniform_power_taylor hD hk hr0 (hAbs r hr t).1 (hAbs r hr t).2
      n hn hpd (hOutside r hr t)
    simpa only [W,L,a,p,δ,sq_abs,mul_assoc,neg_mul] using hh
  calc
    _ ≤ ∫ t, |W (r,t)| ∂τ := abs_integral_le_integral_abs
    _ ≤ ∫ t, L*Real.exp (-(a*r))*(δ t)^2 ∂τ :=
      integral_mono_of_nonneg (ae_of_all _ fun t => abs_nonneg _) 
        (hδ₂I.const_mul _) (ae_of_all _ hpw)
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := mul_le_mul_of_nonneg_left hcon
        (show 0≤L*Real.exp (-(a*r)) by positivity)
      exact h.trans_eq (by dsimp [L,a,p]; ring)
end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.integrated_taylor_bound
