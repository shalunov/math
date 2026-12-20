module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

def root (r : ℝ) : ℝ := (2+r-Real.sqrt (r*(r+4)))/2

def rootCoord (u : ℝ) : ℝ := (Real.sqrt (u^2+4)-u)/2

def envelope (M s : ℝ) : ℝ := root (s^2/M)

theorem rootCoord_pos (u : ℝ) : 0<rootCoord u := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤u^2+4 by positivity)
  have hnon := Real.sqrt_nonneg (u^2+4)
  unfold rootCoord
  by_contra! h
  nlinarith [sq_nonneg u, mul_nonneg (show 0≤u-Real.sqrt (u^2+4) by linarith)
    (show 0≤u+Real.sqrt (u^2+4) by linarith)]

theorem rootCoord_relation (u : ℝ) :
    (rootCoord u)^2+u*rootCoord u=1 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤u^2+4 by positivity)
  unfold rootCoord
  nlinarith

theorem rootCoord_sq {u : ℝ} (hu : 0≤u) : root (u^2)=(rootCoord u)^2 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤u^2+4 by positivity)
  have hr : Real.sqrt (u^2*(u^2+4))=u*Real.sqrt (u^2+4) := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu]
  rw [root,hr,rootCoord]
  nlinarith

theorem rootCoord_hasDeriv (u : ℝ) :
    HasDerivAt rootCoord (-(rootCoord u)^2/(1+(rootCoord u)^2)) u := by
  have h : 0<u^2+4 := by positivity
  have hs := Real.sq_sqrt h.le
  let v := Real.sqrt (u^2+4)
  have hv : 0<v := Real.sqrt_pos.mpr h
  have hd₀ : HasDerivAt (fun x : ℝ=>x^2+4) (2*u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const 4
  have hd := ((hd₀.sqrt h.ne').sub (hasDerivAt_id u)).div_const (2:ℝ)
  change HasDerivAt rootCoord ((2*u/(2*v)-1)/2) u at hd
  have hrel : v*rootCoord u=1+(rootCoord u)^2 := by
    unfold v rootCoord
    nlinarith only [hs]
  have he : -(rootCoord u)^2/(1+(rootCoord u)^2)=((2*u)/(2*v)-1)/2 := calc
    _ = -(rootCoord u)/v := by
      rw [←hrel]
      field_simp [hv.ne',(rootCoord_pos u).ne']
    _ = _ := by
      unfold rootCoord
      change -((v-u)/2)/v=_
      field_simp [hv.ne']
      ring
  rwa [←he] at hd

theorem rootCoord_at_infty : Tendsto rootCoord atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
  · exact Eventually.of_forall fun u=>(rootCoord_pos u).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [←one_div]
    apply (le_div_iff₀ hu).mpr
    rw [mul_comm]
    linarith only [rootCoord_relation u,sq_nonneg (rootCoord u)]

def envelopePrimitive (k : ℕ) (u : ℝ) : ℝ :=
  -((rootCoord u)^(2*k+1))/((2*k+1:ℕ):ℝ) -
    (rootCoord u)^(2*k+3)/((2*k+3:ℕ):ℝ)

theorem envelopePrimitive_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (envelopePrimitive k) ((rootCoord u)^(2*(k+1))) u := by
  have hp (n : ℕ) :
      HasDerivAt (fun u=>((rootCoord u)^(n+1))/((n+1:ℕ):ℝ))
        ((rootCoord u)^n*(-(rootCoord u)^2/(1+(rootCoord u)^2))) u := by
    have hd := ((rootCoord_hasDeriv u).pow (n+1)).div_const ((n+1:ℕ):ℝ)
    have hdp : ((n+1:ℕ):ℝ)≠0 := by positivity
    simp only [Nat.add_sub_cancel] at hd
    have he :
        ((n+1:ℕ):ℝ)*rootCoord u^n*(-rootCoord u^2/(1+rootCoord u^2))/((n+1:ℕ):ℝ)
          = rootCoord u^n*(-rootCoord u^2/(1+rootCoord u^2)) := by
      field_simp [hdp]
    rw [he] at hd
    exact hd
  have hh := ((hp (2*k)).neg.sub (hp (2*k+2)))
  let x := rootCoord u
  have hd : (1:ℝ)+x^2≠0 := by positivity
  have he : x^(2*(k+1))= -(x^(2*k)*(-x^2/(1+x^2)))-x^(2*k+2)*(-x^2/(1+x^2)) := by
    rw [show 2*(k+1)=2*k+2 by omega,pow_add]
    field_simp [hd]
    ring
  rw [he]
  have hf : envelopePrimitive k=
      (-fun a=>rootCoord a^(2*k+1)/((2*k+1:ℕ):ℝ))-
      fun a=>rootCoord a^(2*k+2+1)/((2*k+2+1:ℕ):ℝ) := by
    funext a
    simp only [envelopePrimitive,Pi.sub_apply,Pi.neg_apply,neg_div]
  rw [hf]
  exact hh

theorem envelopePrimitive_at_infty (k : ℕ) : Tendsto (envelopePrimitive k) atTop (𝓝 0) := by
  have h₁ := ((rootCoord_at_infty.pow (2*k+1)).neg.div_const ((2*k+1:ℕ):ℝ)).sub
    ((rootCoord_at_infty.pow (2*k+3)).div_const ((2*k+3:ℕ):ℝ))
  change Tendsto (fun u=>-(rootCoord u^(2*k+1))/((2*k+1:ℕ):ℝ)-rootCoord u^(2*k+3)/((2*k+3:ℕ):ℝ)) atTop (𝓝 0)
  simpa only [neg_div,zero_pow (show 2*k+1≠0 by omega),
    zero_pow (show 2*k+3≠0 by omega),neg_zero,zero_div,sub_zero] using h₁

/-- The three source envelope integrals, in fact for every positive
integer power j=k+1. This uses one elementary antiderivative, not
hyperbolic change-of-variables or a numerical integral. -/
theorem envelope_integral (M : ℝ) (hM : 0<M) (k : ℕ) :
    IntegrableOn (fun s=>envelope M s^(k+1)) (Ioi (0:ℝ)) volume ∧
    (∫ s in Ioi (0:ℝ),envelope M s^(k+1)) =
      Real.sqrt M*(1/((2*k+1:ℕ):ℝ)+1/((2*k+3:ℕ):ℝ)) := by
  let r := Real.sqrt M
  have hr : 0<r := Real.sqrt_pos.mpr hM
  have hr2 : r^2=M := Real.sq_sqrt hM.le
  let P := fun u=>rootCoord u^(2*(k+1))
  have hD (u : ℝ) (_ : u∈Ici (0:ℝ)) : HasDerivAt (envelopePrimitive k) (P u) u :=
    envelopePrimitive_deriv k u
  have hN (u : ℝ) (_ : u∈Ioi (0:ℝ)) : 0≤P u := pow_nonneg (rootCoord_pos u).le _
  have hi : IntegrableOn P (Ioi (0:ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hD hN (envelopePrimitive_at_infty k)
  have hInt : (∫ u in Ioi (0:ℝ),P u)=1/((2*k+1:ℕ):ℝ)+1/((2*k+3:ℕ):ℝ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hN (envelopePrimitive_at_infty k)]
    have h0 : rootCoord 0=1 := by
      unfold rootCoord
      norm_num [show Real.sqrt (4:ℝ)=2 by
        rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    simp only [envelopePrimitive,h0,one_pow,zero_sub,neg_sub]
    ring
  have he (s : ℝ) (hs : s∈Ioi (0:ℝ)) : envelope M s^(k+1)=P (r⁻¹*s) := by
    have hEq : s^2/M=(r⁻¹*s)^2 := by rw [←hr2]; field_simp [hr.ne']
    unfold envelope
    rw [hEq,rootCoord_sq (mul_nonneg (inv_nonneg.mpr hr.le) hs.le),←pow_mul]
  have hIr : IntegrableOn (fun s=>P (r⁻¹*s)) (Ioi (0:ℝ)) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff P 0 (inv_pos.mpr hr)).mpr
    simpa only [mul_zero] using hi
  refine ⟨hIr.congr_fun (fun s hs=>(he s hs).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_comp_mul_left_Ioi P 0 (inv_pos.mpr hr),mul_zero,inv_inv,smul_eq_mul,hInt]

theorem envelope_subtraction_integral (M : ℝ) (hM : 0<M) :
    IntegrableOn (fun s=>M-s^2*envelope M s) (Ioi (0:ℝ)) volume ∧
    (∫ s in Ioi (0:ℝ),M-s^2*envelope M s)=32/15*M*Real.sqrt M := by
  have he (s : ℝ) (hs : s∈Ioi (0:ℝ)) :
      M-s^2*envelope M s=M*(2*envelope M s-(envelope M s)^2) := by
    let r := Real.sqrt M
    have hr : 0<r := Real.sqrt_pos.mpr hM
    have hr2 : r^2=M := Real.sq_sqrt hM.le
    let u := s/r
    have hu : 0≤u := div_nonneg hs.le hr.le
    have hsc : s^2=M*u^2 := by unfold u; rw [←hr2]; field_simp [hr.ne']
    have hE : envelope M s=(rootCoord u)^2 := by
      unfold envelope
      rw [hsc,mul_div_cancel_left₀ _ hM.ne',rootCoord_sq hu]
    have hq := rootCoord_relation u
    have hq' := congrArg (fun t : ℝ=>t^2) (show u*rootCoord u=1-(rootCoord u)^2 by linarith)
    rw [hsc,hE]
    linear_combination -M*hq'
  have h₁ := envelope_integral M hM 0
  have h₂ := envelope_integral M hM 1
  norm_num at h₁ h₂
  have hIp : IntegrableOn (fun s=>M*(2*envelope M s-(envelope M s)^2)) (Ioi (0:ℝ)) volume :=
    ((h₁.1.const_mul 2).sub h₂.1).const_mul M
  refine ⟨hIp.congr_fun (fun s hs=>(he s hs).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_const_mul,integral_sub (h₁.1.const_mul 2) h₂.1,
    integral_const_mul,h₁.2,h₂.2]
  ring

end SKCold.Deficit
end
#print axioms SKCold.Deficit.rootCoord_hasDeriv
#print axioms SKCold.Deficit.envelope_integral
#print axioms SKCold.Deficit.envelope_subtraction_integral
