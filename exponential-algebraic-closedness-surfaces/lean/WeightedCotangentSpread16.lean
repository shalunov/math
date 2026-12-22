module
public import WeightedOriginalPhysicalBank16
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.Integer
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]
abbrev Kf (R:Type)[CommRing R][IsDomain R]:=FractionRing R
abbrev km := KaehlerDifferential.map ℂ ℂ R (Kf R)
/-- A *single nonzero* regular cut spreads a differential relation from the function
field back to the original coordinate ring, even if its Kähler module has torsion. -/
theorem spread_form {J:Type}[Fintype J](z:Ω[R⁄ℂ])(v:J→Ω[R⁄ℂ])(c:J→Kf R)
    (h:km z=∑i,c i • km (v i)):
    ∃u:R,u≠0 ∧ ∃N:J→R,(∀i,algebraMap R (Kf R) (N i)=algebraMap R (Kf R) u*c i) ∧
      u • z=∑i,N i • v i:=by
  obtain ⟨b,bh⟩:=IsLocalization.exist_integer_multiples_of_finite R⁰ c
  choose B bB using bh
  have eq:km ((b:R) • z-∑i,B i • v i)=0:=by
    rw [map_sub,map_sum,map_smul,h,Finset.smul_sum,sub_eq_zero]
    apply Finset.sum_congr rfl;intro i _
    rw [map_smul,←IsScalarTower.algebraMap_smul (Kf R) (B i),bB]
    rw [←smul_assoc]
  obtain ⟨s,hs⟩:=(IsLocalizedModule.eq_zero_iff R⁰ (km (R:=R))).mp eq
  refine ⟨s.val*b.val,mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (mem_nonZeroDivisors_iff_ne_zero.mp b.property),
    fun i=>s.val*B i,?_,?_⟩
  · intro i;rw [map_mul,map_mul,bB,Algebra.smul_def,mul_assoc]
  · rw [smul_sub,sub_eq_zero] at hs
    change s.val • ((b:R) • z)=s.val • ∑i,B i • v i at hs
    simpa only [Finset.smul_sum,smul_smul] using hs

/-- Every genuine regular specialization and analytic tangent derivation reads the
same relation. No injection of the coordinate ring at the physical point is required. -/
theorem specialized_form {J E:Type}[Fintype J][Field E][Algebra ℂ E][Algebra R E][IsScalarTower ℂ R E]
    (d:Derivation ℂ R E)(z:Ω[R⁄ℂ])(v:J→Ω[R⁄ℂ])(u:R)(N:J→R)
    (eq:u • z=∑i,N i • v i)(nz:algebraMap R E u≠0):
    d.liftKaehlerDifferential z=∑i,(algebraMap R E (N i)/algebraMap R E u)*d.liftKaehlerDifferential (v i):=by
  have lift:=congrArg d.liftKaehlerDifferential eq
  rw [map_smul,map_sum] at lift;simp only [map_smul,Algebra.smul_def] at lift
  apply (mul_right_inj' nz).mp;rw [Finset.mul_sum,lift]
  apply Finset.sum_congr rfl;intro i _;field_simp

end EAC.ResultI.Weighted15.Leaf16.Spread
end
