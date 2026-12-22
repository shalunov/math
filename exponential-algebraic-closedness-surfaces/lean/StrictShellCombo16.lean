module
public import StrictShellPairLaw16
public import StrictCompactShellIdentities16
public import StrictShellCompactSuffices16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {X:Type*}[MeasurableSpace X]
def shellCombo (Z:X→ℝ×ℝ)(Y:X→ℝ)(e b l v:X→ℝ)(q:ℝ)(χ η g:ℝ→ℝ)(x:X):ℝ:=
  (tensor Z Y (deriv χ) η g x-tensor Z Y χ η (deriv g) x)*e x+tensor Z Y χ (deriv η) g x*b x+
    tensor Z Y χ η (deriv g) x*l x+q*(tensor Z Y χ η g x*v x)
/-- Contract a Stokes row with the normalized compact radial and translation
cutoffs. The mixed real-time term vanishes by translation, irrespective of its
actual radial character γ. -/
theorem integrate_combo (μ:Measure X)(Z:X→ℝ×ℝ)(Y:X→ℝ)(e b l v:X→ℝ)(q β γ:ℝ)
    (E B L V:(ℝ→ℝ)→ℝ)(he:PairLaw μ Z Y e β E)(hb:PairLaw μ Z Y b γ B)(hl:PairLaw μ Z Y l β L)(hv:PairLaw μ Z Y v β V)
    (χ η g:ℝ→ℝ)(cs:ContDiff ℝ ∞ χ)(es:ContDiff ℝ ∞ η)(gs:ContDiff ℝ ∞ g)(ck:HasCompactSupport χ)(ek:HasCompactSupport η)(gk:HasCompactSupport g)
    (c1:radialInt β χ=1)(cd:radialInt β (deriv χ) = -β)(e1:(∫b,η b)=1)(ed:(∫b,deriv η b)=0):
    (∫x,shellCombo Z Y e b l v q χ η g x ∂μ)= -β*E g-E (deriv g)+L (deriv g)+q*V g:=by
  obtain ⟨i₁,p₁⟩:=he (deriv χ) η g (cs.continuous_deriv (by simp)) es.continuous gs.continuous ck.deriv ek gk
  obtain ⟨i₂,p₂⟩:=he χ η (deriv g) cs.continuous es.continuous (gs.continuous_deriv (by simp)) ck ek gk.deriv
  obtain ⟨i₃,p₃⟩:=hb χ (deriv η) g cs.continuous (es.continuous_deriv (by simp)) gs.continuous ck ek.deriv gk
  obtain ⟨i₄,p₄⟩:=hl χ η (deriv g) cs.continuous es.continuous (gs.continuous_deriv (by simp)) ck ek gk.deriv
  obtain ⟨i₅,p₅⟩:=hv χ η g cs.continuous es.continuous gs.continuous ck ek gk
  simp only [shellCombo,sub_mul]
  have d₁:=integral_add (((i₁.sub i₂).add i₃).add i₄) (i₅.const_mul q)
  have d₂:=integral_add ((i₁.sub i₂).add i₃) i₄
  have d₃:=integral_add (i₁.sub i₂) i₃
  simp only [Pi.add_apply,Pi.sub_apply] at d₁ d₂ d₃
  rw [d₁,d₂,d₃,integral_sub i₁ i₂,integral_const_mul,p₁,p₂,p₃,p₄,p₅,c1,cd,e1,ed]
  ring
end EAC.ResultI.Weighted15.Shell16
end
