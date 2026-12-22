module
public import StrictAnalyticFactor16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton Cauchy
variable {d:ℕ}

def Data (d:ℕ):= (Fin d→ℕ) × ℕ × ℝ × ℕ
def input (D:Data d) (t:Vec d):Vec d:=stretch D.2.2.1 D.1 D.2.1 (powers D.2.2.2 t)
theorem input_an (D:Data d) (z:Vec d):AnalyticAt ℂ (input D) z:=
  (change_an _ _ _).comp ((scale_an _ _).comp (powers_an _ _))

theorem scalar_prefix (a:Fin d→ℕ) (c:ℂ) (z:Vec d) :
    monom a (c • z)=monom a (fun _=>c)*monom a z:=by
  simp [monom,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
theorem powers_monom (a:Fin d→ℕ) (m:ℕ) (z:Vec d):monom a (powers m z)=monom (fun j=>m*a j) z:=
  Finset.prod_congr rfl (fun i _=>by simp [powers,pow_mul])

/-- Simultaneous, same-sheet preparation of arbitrary auxiliary denominators
and a primitive integral generator, including its joint extension across
the coordinate crossing. -/
theorem primitive_prepared {I:Type*} [Fintype I] (P:Eqn d) (mon:P.Monic) (ir:Irreducible P)
    (dg:0<P.natDegree) (tests:I→BP d) (live:∀i,tests i≠0):
    ∃D:Data d,0<D.2.2.1 ∧ 0<D.2.2.2 ∧
      (∀i,IsMonomial (fun t=>MvPolynomial.eval (input D t) (tests i))) ∧
      ∃s:Vec d→ℂ,AnalyticAt ℂ s 0 ∧ ∀ᶠ t in 𝓝 0,height P (input D t,s t)=0 := by
  classical
  obtain ⟨L,nL,U,V,bez⟩:=discrim P ir dg.ne'
  let T:Option I→BP d:=fun i=>i.elim L tests
  have hT (i):T i≠0:=by cases i with | none=>exact nL | some i=>exact live i
  obtain ⟨w,B,_,_,_,units⟩:=simultaneous_units T hT
  choose e u an hn factors using units
  have near:∀ᶠ z in 𝓝 (0:Vec d),∀i,u i z≠0:=eventually_all.mpr fun i=>(an i 0).continuousAt.eventually_ne (hn i)
  obtain ⟨r,rp,hball⟩:=Metric.mem_nhds_iff.mp near
  let b:=stretch r w B
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have keep (x:Vec d) (hx:x∈punctured d) (j):MvPolynomial.eval (b x) (T j)≠0:=by
    let z:Vec d:=(r:ℂ) • x
    have hz:z∈ball 0 r:=by rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp];have l:=mem_ball_zero_iff.mp (punctured_ball hx);nlinarith
    have tt:Torus z:=fun i=>mul_ne_zero rn (hx i).2
    change MvPolynomial.eval (change w B z) (T j)≠0;rw [factors];exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (tt i))) (hball hz j)
  have ab (x):AnalyticAt ℂ b x:=(change_an w B _).comp (scale_an _ x)
  obtain ⟨m,hm,M,branches⟩:=bounded_sheets P mon b ab (by
    intro x hx y hy bad
    have eq:=congrArg (fun g:Polynomial (BP d)=>(spec g (b x)).eval y) bez
    simp only [spec,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,←derivative_map] at eq
    change _*(spec P (b x)).eval y+_*(spec P (b x)).derivative.eval y=MvPolynomial.eval (b x) L at eq
    rw [hy,bad,mul_zero,mul_zero,zero_add] at eq;exact keep x hx none eq.symm)
  let D:Data d:=(w,B,r,m)
  have p0:powers m (0:Vec d)=0:=funext (fun _=>zero_pow hm.ne')
  refine ⟨D,rp,hm,?_,?_⟩
  · intro i;let j:=some i;let c:=monom (e j) (fun _=>(r:ℂ))
    have nc:c≠0:=Finset.prod_ne_zero_iff.mpr (fun k _=>pow_ne_zero _ rn)
    let H (t:Vec d):=c*u j ((r:ℂ) • powers m t)
    have au:AnalyticAt ℂ H 0:=analyticAt_const.mul ((an j _).comp ((scale_an _ _).comp (powers_an _ _)))
    refine ⟨fun k=>m*e j k,H,au,by simpa [H,p0] using mul_ne_zero nc (hn j),?_⟩
    apply Eventually.of_forall;intro z
    change MvPolynomial.eval (change w B ((r:ℂ) • powers m z)) (T j)=_
    rw [factors,scalar_prefix,powers_monom];unfold H c;ring
  let x:Vec d:=fun _=>1/2
  have hx:x∈punctured d:=fun i=>by constructor <;>norm_num [x,mem_ball_zero_iff]
  let Q:=spec P (input D x)
  obtain ⟨y,rt⟩:=IsAlgClosed.exists_root Q (fun h=>dg.ne' ((mon.natDegree_map (MvPolynomial.eval (input D x))).symm.trans (natDegree_eq_of_degree_eq_some h)))
  obtain ⟨f,_,hol,bounds⟩:=branches x hx y rt
  obtain ⟨s,extn,agr⟩:=bounded_extends f M hol (fun z hz=>(bounds z hz).2)
  have as:AnalyticAt ℂ s 0:=extn _ (fun _=>by norm_num [rad])
  have hw:AnalyticAt ℂ (fun t=>height P (input D t,s t)) 0:=(analytic_height P _).comp ((input_an D 0).prod as)
  refine ⟨s,as,torus_uniqueness hw analyticAt_const ?_⟩
  filter_upwards [ball_mem_nhds (0:Vec d) (show 0<rad by norm_num [rad])] with t ht nz
  have sm:∀i,‖t i‖<rad:=(pi_norm_lt_iff (by norm_num [rad])).mp (mem_ball_zero_iff.mp ht)
  have pt:t∈punctured d:=fun i=>⟨mem_ball_zero_iff.mpr ((sm i).trans (by norm_num [rad])),nz i⟩
  change height P (input D t,s t)=0;rw [agr t pt sm];exact (bounds t pt).1

end EAC.ResultI.Toric16.Kummer
end
