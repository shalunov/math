module
public import WeightedShellCutoffs15
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15
theorem psd_of_rational_tests {E C F:ℝ} (en:0≤E)
    (rat:∀q:ℚ,0≤(q:ℝ)^2*E+2*q*C+F) : C^2≤E*F:=by
  have all:(∀q:ℝ,0≤q^2*E+2*q*C+F):=fun q=>Rat.denseRange_cast.induction_on q
    (isClosed_le continuous_const (by fun_prop)) rat
  rcases eq_or_lt_of_le en with h|ep
  · rw [←h,zero_mul];by_cases cz:C=0
    · simp [cz]
    · let q:=-(F+1)/(2*C)
      have eq:q*(2*C)=-(F+1):=div_mul_cancel₀ _ (mul_ne_zero (by norm_num) cz)
      have :=all q;rw [←h,mul_zero,zero_add] at this;nlinarith
  · let q:=-C/E
    have qq:q*E= -C:=div_mul_cancel₀ _ ep.ne'
    have h:=mul_nonneg (all q) ep.le
    nlinarith [sq_nonneg C,congrArg (fun z:ℝ=>z^2) qq,congrArg (fun z:ℝ=>z*C) qq]

/-- A positive semidefinite matrix of shell measures yields one simultaneous
pointwise PSD representative for its three densities (not one null set per real slope). -/
theorem angular_psd_of_sets {X:Type*} [MeasurableSpace X] (μ:Measure X) {E C F:X→ℝ}
    (ie:Integrable E μ) (ic:Integrable C μ) (iff:Integrable F μ)
    (en:∀ᵐ x ∂μ,0≤E x)
    (sets:∀(q:ℚ) (s:Set X),MeasurableSet s→μ s<⊤→
        0≤(q:ℝ)^2*(∫x in s,E x ∂μ)+2*q*(∫x in s,C x ∂μ)+(∫x in s,F x ∂μ)):
    ∀ᵐ x ∂μ,0≤E x ∧ 0≤F x ∧ C x^2 ≤ E x*F x:=by
  have rat (q:ℚ):∀ᵐ x ∂μ,0≤ (q:ℝ)^2*E x+2*q*C x+F x:=by
    have int:Integrable (fun x=>(q:ℝ)^2*E x+2*q*C x+F x) μ:=((ie.const_mul _).add (ic.const_mul _)).add iff
    apply ae_nonneg_of_forall_setIntegral_nonneg int
    intro s hs fin
    have aa:Integrable (fun x=>(q:ℝ)^2*E x+2*q*C x) (μ.restrict s):=((ie.const_mul ((q:ℝ)^2)).add (ic.const_mul (2*(q:ℝ)))).integrableOn
    rw [integral_add (μ:=μ.restrict s) (f:=fun x=>(q:ℝ)^2*E x+2*q*C x) aa iff.integrableOn,
      integral_add (ie.const_mul ((q:ℝ)^2)).integrableOn (ic.const_mul (2*(q:ℝ))).integrableOn,integral_const_mul,integral_const_mul]
    exact sets q s hs fin
  filter_upwards [ae_all_iff.mpr rat,en] with x hy he
  exact ⟨he,by simpa using hy 0,psd_of_rational_tests he hy⟩
end EAC.ResultI.Weighted15
end
