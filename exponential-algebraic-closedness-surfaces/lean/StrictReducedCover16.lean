module
public import StrictCylindricalLift16
public import Mathlib.Algebra.Squarefree.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone
variable {d:ℕ}

theorem clear_separable (p:Eqn d) (sep:(p.map (algebraMap (BP d) (FractionRing (BP d)))).Separable):
    ∃L:BP d,L≠0 ∧ ∃U V:Eqn d,U*p+V*p.derivative=C L:=by
  let K:=FractionRing (BP d)
  let μ:=algebraMap (BP d) K
  obtain ⟨a,b,hbez⟩:=sep
  obtain ⟨D,hd,a',ha⟩:=clear_polynomial (R:=BP d) a
  obtain ⟨E,he,b',hb⟩:=clear_polynomial (R:=BP d) b
  change a'.map μ=C (μ D)*a at ha
  change b'.map μ=C (μ E)*b at hb
  refine ⟨D*E,mul_ne_zero hd he,C E*a',C D*b',?_⟩
  apply Polynomial.map_injective μ (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,ha,hb,←derivative_map,map_mul]
  change C (μ E)*(C (μ D)*a)*p.map μ+C (μ D)*(C (μ E)*b)*(p.map μ).derivative=_
  calc _ = (C (μ D)*C (μ E))*(a*p.map μ+b*(p.map μ).derivative):=by ring
       _ = _ :=by rw [hbez,mul_one]

/-- Descend the whole square-free support, including components of a repeated
or reducible polynomial, with no localization exceptional at the base point. -/
theorem reduced_majorant (P:Eqn d) (m:P.Monic):
    ∃H:Eqn d,H.Monic ∧ (∃k:ℕ,P∣H^k) ∧
      ∃L:BP d,L≠0 ∧ ∃U V:Eqn d,U*H+V*H.derivative=C L:=by
  let K:=FractionRing (BP d)
  let μ:=algebraMap (BP d) K
  have inj:Function.Injective μ:=IsFractionRing.injective _ _
  obtain ⟨g,k,s,dvd,pow⟩:=exists_squarefree_dvd_pow_of_ne_zero (m.map μ).ne_zero
  have nz:g≠0:=ne_zero_of_dvd_ne_zero (m.map μ).ne_zero dvd
  have lc:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr nz
  obtain ⟨H,eq⟩:=IsIntegrallyClosed.eq_map_mul_C_of_dvd K m dvd
  change H.map μ*C g.leadingCoeff=g at eq
  have lm:H.Monic:=by
    have l:=congrArg leadingCoeff eq
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_map_of_injective inj] at l
    apply inj;change μ (leadingCoeff H)=μ 1;rw [map_one];exact mul_right_cancel₀ lc (l.trans (one_mul _).symm)
  have assoc:g∣H.map μ:=⟨C g.leadingCoeff⁻¹,by
    calc H.map μ=H.map μ*C g.leadingCoeff*C g.leadingCoeff⁻¹:=by rw [mul_assoc,←C_mul,mul_inv_cancel₀ lc,C_1,mul_one]
         _=g*C g.leadingCoeff⁻¹:=by rw [eq]⟩
  have hg:(H.map μ).Separable:=(PerfectField.separable_iff_squarefree.mpr s).of_dvd ⟨_,eq.symm⟩
  refine ⟨H,lm,⟨k,(map_dvd_map μ inj m).mp ?_⟩,clear_separable H hg⟩
  rw [Polynomial.map_pow];exact pow.trans (pow_dvd_pow_of_dvd assoc k)

end EAC.ResultI.Toric16.Kummer
end
