module
public import StrictAngularMoment16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
theorem gramTest (M:Fin n→Fin n→ℂ)(ps:∀v,PositiveValue (rowForm M v v))(a b:Vec n)(q:ℝ):
    0≤q^2*(rowForm M a a).re+2*q*(rowForm M b a).re+(rowForm M b b).re:=by
  have h:=(ps (b+(q:ℂ) • a)).2
  rw [row_affine,row_hermitian M ps b a,Complex.conj_ofReal] at h
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re,←Complex.ofReal_mul] at h
  nlinarith only [h]
theorem true_angular_psd (μ:Measure (Vec n))(M:Fin n→Fin n→Vec n→ℂ)(s l:Vec n→ℝ)(β:ℝ)
    (Z:Vec n→ℝ×ℝ)(Y:Vec n→ℝ)(mz:Measurable Z)(my:Measurable Y)
    (ps:∀ᵐx ∂μ,∀u,PositiveValue (rowForm (fun i j=>M i j x) u u))
    (E:=HermitianPair M s s)(C:=HermitianPair M l s)(F:=HermitianPair M l l)
    (eE:E=HermitianPair M s s:=by rfl)(eC:C=HermitianPair M l s:=by rfl)(eF:F=HermitianPair M l l:=by rfl)
    (me:AEMeasurable E μ)(mc:AEMeasurable C μ)(mf:AEMeasurable F μ)
    (S:Set ℝ)(ms:MeasurableSet S)(q:ℚ)
    (ang:=fun u:Vec n→ℝ=>shellAngularMeasure (posMeasure μ u) β Z Y)
    (eang:ang=(fun u:Vec n→ℝ=>shellAngularMeasure (posMeasure μ u) β Z Y):=by rfl)
    (ie:ang E S<∞)(ip:ang C S<∞)(im:ang (fun x=> -C x) S<∞)(iff:ang F S<∞):
    0≤(q:ℝ)^2*(ang E).real S+2*q*((ang C).real S-(ang (fun x=> -C x)).real S)+(ang F).real S:=by
  subst ang
  let α:=angularAmbient μ β Z Y S
  obtain ⟨ei,er⟩:=angular_moment μ β Z Y E mz my me S ms ie
  obtain ⟨ci,cr⟩:=angular_moment μ β Z Y C mz my mc S ms ip
  obtain ⟨ni,nr⟩:=angular_moment μ β Z Y (fun x=> -C x) mz my mc.neg S ms im
  obtain ⟨fi,fr⟩:=angular_moment μ β Z Y F mz my mf S ms iff
  have non:0≤∫x,(q:ℝ)^2*max (E x) 0+2*q*(max (C x) 0-max (-C x) 0)+max (F x) 0 ∂α:=by
    apply integral_nonneg_of_ae
    filter_upwards [(ambient_ac μ β Z Y S).ae_le ps] with x px
    have g:=gramTest (fun i j=>M i j x) px (gradient s x) (gradient l x) (q:ℝ)
    change 0≤(q:ℝ)^2*HermitianPair M s s x+2*q*HermitianPair M l s x+HermitianPair M l l x at g
    rw [←eE,←eC,←eF] at g
    have eq:max (C x) 0-max (-C x) 0=C x:=by
      rcases le_total 0 (C x) with h|h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    change (0:ℝ)≤_;rw [eq];linarith [mul_le_mul_of_nonneg_left (le_max_left (E x) 0) (sq_nonneg (q:ℝ)),le_max_left (F x) 0]
  have h₁:=integral_add ((ei.const_mul ((q:ℝ)^2)).add ((ci.sub ni).const_mul (2*(q:ℝ)))) fi
  have h₂:=integral_add (ei.const_mul ((q:ℝ)^2)) ((ci.sub ni).const_mul (2*(q:ℝ)))
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  simp only [er,cr,nr,fr]
  dsimp only [α] at non;rw [h₁,h₂,integral_const_mul,integral_const_mul,integral_sub ci ni] at non
  exact non
end EAC.ResultI.Weighted15.Shell16
end
