module
public import ProjectiveEndsRootGrowth15
@[expose] public section
noncomputable section
open Set Polynomial Filter Topology
open scoped Classical NNReal
namespace EAC.ResultI.Pivot15.Ends
open StrictCone

def exterior (R:ℝ) (u:Vec 2):Prop:=R<‖u 0‖ ∨ R<‖u 1‖
def axes (horizontal:Bool) (w z:ℂ):Vec 2:=if horizontal then ![z,w] else ![w,z]
theorem axes_analytic (h:Bool) (w z:ℂ):AnalyticAt ℂ (axes h w) z:=by
  apply analyticAt_pi_iff.mpr;intro j;fin_cases j <;> cases h <;> first | exact analyticAt_const | exact analyticAt_id
theorem axes_ext (h:Bool) (R:ℝ) (w z:ℂ) (far:R<‖w‖):exterior R (axes h w z):=by
  cases h <;> simp [exterior,axes,far]
theorem axes_bound (h:Bool) (w z:ℂ) (hz:1≤‖z‖): (rad (axes h w z):ℝ)≤(2+‖w‖)*‖z‖:=by
  have b:‖axes h w z‖≤‖w‖+‖z‖:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro j
    cases h <;> fin_cases j <;> simp [axes]
  change 1+‖axes h w z‖≤_
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg w)]
theorem axis_bdd {f:Vec 2→ℂ} (gf:Grows (fun u=>‖f u‖₊)) (h:Bool) (w z:ℂ):
    ∃C:ℝ,∀ᶠ y in 𝓝 z,‖f (axes h w y)‖≤C:=by
  obtain ⟨d,M,b⟩:=gf
  let a:=axes h w
  have ct:ContinuousAt (fun y=> (M:ℝ)*(1+‖a y‖)^d) z:=by
    exact continuousAt_const.mul ((continuousAt_const.add (axes_analytic h w z).continuousAt.norm).pow d)
  have lim:=ct.eventually_le_const (lt_add_one ((M:ℝ)*(1+‖a z‖)^d))
  refine ⟨(M:ℝ)*(1+‖a z‖)^d+1,lim.mono fun y hy=>?_⟩
  exact (show ‖f (a y)‖≤(M:ℝ)*(1+‖a y‖)^d by exact_mod_cast b (a y)).trans hy

theorem exterior_poly (R:ℝ) (D:BasePoly) (f:Vec 2→ℂ) (gf:Grows (fun u=>‖f u‖₊))
    (hol:∀u,exterior R u→MvPolynomial.eval u D≠0→AnalyticAt ℂ f u):
    ∃Q:BasePoly,∀u,exterior R u→MvPolynomial.eval u D^2*f u=MvPolynomial.eval u Q:=by
  let g:=fun u:Vec 2=>MvPolynomial.eval u D
  let F:=fun u:Vec 2=>g u^2*f u
  have gF:Grows (fun u=>‖F u‖₊):=by simpa [F,g,nnnorm_mul,nnnorm_pow] using
    ((poly_grows (poly_eval D)).pow 2).mul gf
  obtain ⟨d,M,bd⟩:=gF
  have line (h:Bool) (w:ℂ) (far:R<‖w‖):
      ∃p:ℂ[X],p.natDegree≤d ∧ ∀z,F (axes h w z)=p.eval z:=by
    apply line_polynomial
    · apply clear_discriminant (fun z=>g (axes h w z)) (fun z=>f (axes h w z))
      · intro z;exact ((polynomial_analytic D _).comp (axes_analytic h w z)).differentiableAt
      · intro z nz;exact ((hol _ (axes_ext h R w z far) nz).comp (axes_analytic h w z)).differentiableAt
      exact axis_bdd gf h w
    refine ⟨(M:ℝ)*(2+‖w‖)^d,by positivity,fun z hz=>?_⟩
    calc
      _ ≤ (M:ℝ)*(rad (axes h w z):ℝ)^d:=by exact_mod_cast bd _
      _ ≤ (M:ℝ)*((2+‖w‖)*‖z‖)^d:=by gcongr;exact axes_bound h w z hz
      _ = _:=by rw [mul_pow];ring
  let F2:=fun (x y:ℂ)=>F ![x,y]
  have both:=exterior_tensor R d F2 (line true) (line false)
  let embed:Fin 2→ℂ[X]→BasePoly:=fun i p=>aeval (MvPolynomial.X i) p
  have emb (i) (p:ℂ[X]) (u:Vec 2):MvPolynomial.eval u (embed i p)=p.eval (u i):=by
    have e:=aeval_algHom_apply (MvPolynomial.aeval u) (MvPolynomial.X i:BasePoly) p
    simpa [embed,MvPolynomial.aeval_eq_eval₂Hom,MvPolynomial.eval₂Hom_C_eq_bind₁,coe_aeval_eq_eval] using e.symm
  refine ⟨∑i,∑j,embed 0 (L R d i)*embed 1 (L R d j)*MvPolynomial.C (F2 (grid R d i) (grid R d j)),?_⟩
  intro u hu
  have eta:![u 0,u 1]=u:=by ext i;fin_cases i <;> rfl
  have ok:=both (u 0) (u 1) hu
  change F ![u 0,u 1]=_ at ok
  rw [eta] at ok
  simpa [Tensor,emb] using ok
end EAC.ResultI.Pivot15.Ends
end

