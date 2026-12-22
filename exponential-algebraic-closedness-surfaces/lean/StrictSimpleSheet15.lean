module
public import StrictSheetEquation15
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 Normal14
variable {d:ℕ}
theorem constant_germ {P:BP d} {x:Vec d} (g:(fun b=>MvPolynomial.eval b P)=ᶠ[𝓝 x] fun _=>0):P=0:=by
  have an:AnalyticOnNhd ℂ (fun z=>MvPolynomial.eval z P) univ:=fun z _=>polynomial_analytic P z
  apply MvPolynomial.funext
  exact fun z=>(an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ x) g (mem_univ z)).trans (map_zero _).symm

theorem remove_head_zero {x:Vec (d+1)} {f:Vec (d+1)→ℂ} (an:AnalyticAt ℂ f x) (h:∀ᶠ z in 𝓝 x,z 0≠0→f z=0):
    f=ᶠ[𝓝 x] fun _=>0:=by
  by_contra bad
  have nz:¬(fun z:Vec (d+1)=>z 0)=ᶠ[𝓝 x] (fun _=>0):=by
    intro eq
    exact MvPolynomial.X_ne_zero (0:Fin (d+1)) (constant_germ (P:=MvPolynomial.X 0) (by simpa only [MvPolynomial.eval_X] using eq))
  have non:=germ_domain _ _ x ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _) an nz bad
  exact non (h.mono (fun z hz=>by by_cases ht:z 0=0 <;> simp_all))

def sheetEq (P:Polynomial (BP d)) (f:Vec d→ℂ) (x:Vec d):Prop:= (fun z=>height P (z,f z))=ᶠ[𝓝 x] fun _=>0
theorem minimal_sheet {f:Vec d→ℂ} {x:Vec d} (rel:∃P:Polynomial (BP d),P≠0 ∧sheetEq P f x):
    ∃P:Polynomial (BP d),P≠0 ∧sheetEq P f x ∧¬sheetEq P.derivative f x:=by
  classical
  let good (k:ℕ):=∃P:Polynomial (BP d),P≠0 ∧sheetEq P f x ∧P.natDegree=k
  have ex:∃k,good k:=by obtain ⟨P,nz,hp⟩:=rel;exact ⟨_,P,nz,hp,rfl⟩
  obtain ⟨P,nz,root,eq⟩:=Nat.find_spec ex
  refine ⟨P,nz,root,?_⟩
  intro zero
  have positive:P.natDegree≠0:=by
    intro hp;have pc:=eq_C_of_natDegree_eq_zero hp
    have vanish: (fun z=>MvPolynomial.eval z (P.coeff 0))=ᶠ[𝓝 x] (fun _=>0):=by
      change (fun z=>height P (z,f z))=ᶠ[𝓝 x] fun _=>0 at root
      conv at root=>lhs;intro z;rw [pc]
      simpa only [height,spec,Polynomial.map_C,Polynomial.eval_C] using root
    exact nz (pc.trans (by simp [constant_germ vanish]))
  exact Nat.find_min ex (eq ▸ natDegree_derivative_lt positive) ⟨P.derivative,derivative_ne_zero.mpr positive,zero,rfl⟩
end EAC.ResultI.Phase15
end
