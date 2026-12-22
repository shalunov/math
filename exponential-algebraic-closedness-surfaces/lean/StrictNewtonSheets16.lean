module
public import StrictPowerRoots16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton
variable {d:ℕ}

theorem discrim (p : Polynomial (BP d)) (hp : Irreducible p)
    (hd : p.natDegree ≠ 0) :
    ∃ D : BP d, D ≠ 0 ∧ ∃ a b : Polynomial (BP d),
      a*p + b*p.derivative = C D := by
  classical
  let K := FractionRing (BP d)
  let μ := algebraMap (BP d) K
  have hmu : Function.Injective μ := IsFractionRing.injective _ _
  have hir : Irreducible (p.map μ) :=
    ((hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp
  obtain ⟨a,b,hbez⟩ := hir.separable
  obtain ⟨D,hd',a',ha⟩ := clear_polynomial (R := BP d) a
  obtain ⟨e,he,b',hb⟩ := clear_polynomial (R := BP d) b
  change a'.map μ = C (μ D) * a at ha
  change b'.map μ = C (μ e) * b at hb
  refine ⟨D*e,mul_ne_zero hd' he,C e * a',C D * b',?_⟩
  apply Polynomial.map_injective μ hmu
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    ha,hb,← derivative_map, map_mul]
  change C (μ e) * (C (μ D) * a) * p.map μ + C (μ D) * (C (μ e) * b) * (p.map μ).derivative = _
  calc
    _ = (C (μ D) * C (μ e)) * (a * p.map μ + b * (p.map μ).derivative) := by ring
    _ = _ := by rw [hbez,mul_one]

theorem change_an (w:Fin d→ℕ) (B:ℕ) (z:Vec d):AnalyticAt ℂ (change w B) z:=by
  have core:AnalyticAt ℂ (clock (d:=d)) z:=Finset.univ.analyticAt_fun_prod fun i _=>
    analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) z from analyticAt_id) i
  exact analyticAt_pi_iff.mpr fun i=>(analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) z from analyticAt_id) i).mul (core.pow _)
def stretch (r:ℝ) (w:Fin d→ℕ) (B:ℕ) (z:Vec d):Vec d:=change w B ((r:ℂ) • z)

theorem actual_sheets {I:Type*} [Fintype I] (P:Eqn d) (mon:P.Monic) (ir:Irreducible P)
    (deg:0<P.natDegree) (tests:I→ BP d) (tn:∀i,tests i≠0):
    ∃(w:Fin d→ℕ)(B:ℕ)(r:ℝ)(m:ℕ)(M:ℝ),0<r ∧ 0<m ∧
      (∀v:Vec d,Torus v→∃z,Torus z ∧ stretch r w B z=v) ∧
      (∀z∈punctured d,∀i,MvPolynomial.eval (stretch r w B z) (tests i)≠0) ∧
      ∀x∈punctured d,∀y,(spec P (stretch r w B (powers m x))).eval y=0 →
      ∃f:Vec d→ℂ,f x=y ∧ AnalyticOnNhd ℂ f (punctured d) ∧
        ∀z∈punctured d,(spec P (stretch r w B (powers m z))).eval (f z)=0 ∧ ‖f z‖≤M := by
  classical
  obtain ⟨D,dn,a,c,bez⟩:=discrim P ir deg.ne'
  let T:Option I→BP d:=fun i=>i.elim D tests
  have live (i):T i≠0:=by cases i with | none=>exact dn | some i=>exact tn i
  obtain ⟨w,B,_,_,onto,units⟩:=simultaneous_units T live
  choose e u an hn factors using units
  have near:∀ᶠ z in 𝓝 (0:Vec d),∀i,u i z≠0:=eventually_all.mpr fun i=>(an i 0).continuousAt.eventually_ne (hn i)
  obtain ⟨r,rp,hball⟩:=Metric.mem_nhds_iff.mp near
  let b:=stretch r w B
  have rne:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have keep (x:Vec d) (hx:x∈punctured d) (j):MvPolynomial.eval (b x) (T j)≠0:=by
    let z:Vec d:=(r:ℂ) • x
    have hz:z∈ball 0 r:=by
      rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      have lt:=mem_ball_zero_iff.mp (punctured_ball hx);nlinarith
    have hzt:Torus z:=fun i=>mul_ne_zero rne (hx i).2
    change MvPolynomial.eval (change w B z) (T j)≠0
    rw [factors];exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (hzt i))) (hball hz j)
  have analytic (x):AnalyticAt ℂ b x:=(change_an w B _).comp ((show AnalyticAt ℂ (fun _:Vec d=>(r:ℂ)) x from analyticAt_const).fun_smul (show AnalyticAt ℂ (id:Vec d→Vec d) x from analyticAt_id))
  obtain ⟨m,hm,M,all⟩:=bounded_sheets P mon b analytic (by
    intro x hx y hy bad
    have eq:=congrArg (fun g:Polynomial (BP d)=>(spec g (b x)).eval y) bez
    simp only [spec,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,←derivative_map] at eq
    change _*(spec P (b x)).eval y+_*(spec P (b x)).derivative.eval y=MvPolynomial.eval (b x) D at eq
    rw [hy,bad,mul_zero,mul_zero,zero_add] at eq;exact keep x hx none eq.symm)
  refine ⟨w,B,r,m,M,rp,hm,?_,fun x hx i=>keep x hx (some i),all⟩
  intro x hx;obtain ⟨t,ht,eq⟩:=onto x hx
  refine ⟨(r:ℂ)⁻¹ • t,fun i=>mul_ne_zero (inv_ne_zero rne) (ht i),?_⟩
  simpa [stretch,smul_smul,rne] using eq

end EAC.ResultI.Toric16.Kummer
end
