module
public import WeightedPrescribedAtlas15
public import WeightedFaceDirections15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open Normal14 Polynomial
variable {d:ℕ}

/-- For an algebraic readout which is zero at the basepoint, it either
remains zero or leaves the polynomial's root set. One generic principal
open works for all continuous local sheets simultaneously. Multiplicities
are removed at zero before specializing, not ignored after specializing. -/
theorem principal_root_gap (p:Polynomial (BP d)) (pn:p≠0):
    ∃D:BP d,D≠0 ∧ ∀u:Vec d,MvPolynomial.eval u D≠0→∀ᶠ z in 𝓝 (u,(0:ℂ)),height p z=0→z.2=0:=by
  obtain ⟨q,hq,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn 0
  simp only [C_0,sub_zero] at hq nd
  have nz:q.coeff 0≠0:=fun h=>nd (X_dvd_iff.mpr h)
  refine ⟨q.coeff 0,nz,?_⟩
  intro u hu
  have nq:height q (u,0)≠0:=by simpa only [height,spec,←coeff_zero_eq_eval_zero,coeff_map] using hu
  filter_upwards [(analytic_height q (u,0)).continuousAt.eventually_ne nq] with z zq hp
  change (spec p z.1).eval z.2=0 at hp
  rw [hq] at hp
  simp only [spec,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X] at hp
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp).resolve_right zq)

def realBase (v:Fin d→ℝ):Vec d:=fun i=>(v i:ℂ)
theorem realBase_cont:Continuous (realBase (d:=d)):=by unfold realBase;fun_prop
def ccPoly (p:BP d):BP d:=MvPolynomial.map (starRingEnd ℂ) p
theorem ccPoly_real (v:Fin d→ℝ) (p:BP d):MvPolynomial.eval (realBase v) (ccPoly p)=conj (MvPolynomial.eval (realBase v) p):=by
  rw [ccPoly,MvPolynomial.eval_map,MvPolynomial.eval₂_comp]
  congr 1;funext i;exact (Complex.conj_ofReal _).symm

def ccReadout (p:Polynomial (BP d)):Polynomial (BP d):=p.map (MvPolynomial.map (starRingEnd ℂ))
theorem ccReadout_real (v:Fin d→ℝ) (z:ℂ) (p:Polynomial (BP d)):
    height (ccReadout p) (realBase v,conj z)=conj (height p (realBase v,z)):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [ccReadout,height,spec,Polynomial.map_add,eval_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial k c =>
    simp only [ccReadout,height,spec,Polynomial.map_monomial,Polynomial.eval_monomial,map_mul,map_pow,←ccPoly_real,ccPoly]
end EAC.ResultI.Weighted15
end
