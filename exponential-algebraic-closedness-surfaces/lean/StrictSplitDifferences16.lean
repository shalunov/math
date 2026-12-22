module
public import StrictBaseGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d k:ℕ}

def excluding (i j:Fin k):Finset (Fin k):=(Finset.univ.erase i).erase j
theorem pair_roots (Q:Polynomial ℂ) (f:Fin k→ℂ) (decomp:∀z,Q.eval z=∏l,(z-f l))
    (i j:Fin k) (ij:i≠j):
    Q.eval (f i)=0 ∧ Q.derivative.eval (f i)=(f i-f j)*(∏l∈excluding i j,(f i-f l)):=by
  classical
  let g (l:Fin k):Polynomial ℂ:=X-C (f l)
  have prod:Q=∏l,g l:=Polynomial.funext fun z=>by simp [decomp,g,eval_prod]
  have split:Q=g i*(g j*(∏l∈excluding i j,g l)):=by
    rw [prod,←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    congr 1;exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩)).symm
  rw [split,derivative_mul]
  simp [g,eval_prod]

/-- On a discriminant-monomial chart the differences of every pair of sheets
are monomials times honest nonzero holomorphic units. Obtained from Bezout,
without assuming factoriality or an unramified normalization at the boundary. -/
theorem differences (P V U:Eqn d) (L:BP d) (bez:U*P+V*P.derivative=C L)
    (x:Vec d→Vec d) (ax:AnalyticAt ℂ x 0) (ml:IsMonomial (fun t=>MvPolynomial.eval (x t) L))
    (f:Fin k→Vec d→ℂ) (af:∀i,AnalyticAt ℂ (f i) 0)
    (dec:∀ᶠ t in 𝓝 (0:Vec d),∀y,height P (x t,y)=∏i,(y-f i t)):
    ∀i j,i≠j→IsMonomial (fun t=>f i t-f j t):=by
  intro i j ij
  let g (t:Vec d):=height V (x t,f i t) * ∏l∈excluding i j,(f i t-f l t)
  have ag:AnalyticAt ℂ g 0:=((analytic_height V _).comp (ax.prod (af i))).mul
    (Finset.analyticAt_fun_prod _ fun l _=>(af i).sub (af l))
  apply mon_factor ((af i).sub (af j)) ag ml
  filter_upwards [dec] with t h
  have r:=pair_roots (spec P (x t)) (fun l=>f l t) h i j ij
  have eq:=congrArg (fun a:Eqn d=>(spec a (x t)).eval (f i t)) bez
  simp only [spec,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,←derivative_map] at eq
  change _*(spec P (x t)).eval (f i t)+height V (x t,f i t)*(spec P (x t)).derivative.eval (f i t)=MvPolynomial.eval (x t) L at eq
  rw [r.1,mul_zero,zero_add,r.2] at eq;unfold g;calc
    _ = height V (x t,f i t)*((f i t-f j t)*∏l∈excluding i j,(f i t-f l t)) :=by simp only [Pi.sub_apply];ring
    _ = _ :=eq

end EAC.ResultI.Toric16.Kummer
end
