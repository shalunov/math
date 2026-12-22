module
public import ECCountMarkedSection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix MvPolynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open StrictCone.Trace16 Weighted15
variable {n d:ℕ}{J:Type}[Fintype J]

structure ExhaustedSection (W:Set (Point n))(E:J→Set (Point n))(N:Space n→L[ℝ]Space d)(r:Space d) where
  g:Vec d→Vec n
  analytic:AnalyticAt ℂ g 0
  modulus:N (realVector (g 0))=r
  patch:∀ᶠu in 𝓝 (0:Vec d),(0,expo (g u))∈W ∧(∀j,(0,expo (g u))∉E j) ∧extendReal N.toLinearMap (g u-g 0)=u
  s:Vec n→Vec d
  continuous:ContinuousAt s (expo (g 0))
  anchor:s (expo (g 0))=0
  exhaustive:∀ᶠy in 𝓝 (expo (g 0)),(0,y)∈W→expo (g (s y))=y

/-- The normal section exhausts ALL nearby points of the full input support
at the original requested real normal target, not merely an open piece of
one chosen irreducible parametrized component. -/
theorem exhausted_section {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    (E:J→Set (Point n))(closed:∀j,ClosedG (E j))(small:∀j,¬AtLeast (E j) Prod.snd d)
    (N:Space n→L[ℝ]Space d)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N '' Trop W)
    (r:Space d):Nonempty (ExhaustedSection W E N r):=by
  classical
  let M:=LinearMap.toMatrix' N.toLinearMap
  have em:M.mulVec=N:=funext (fun z=>LinearMap.toMatrix'_mulVec _ z)
  obtain ⟨A,sub,mod,cloud⟩:=choose_cloud cl fixed upper M U op ne (em ▸ sp)
  have fixA(p)(hp:p∈A):p.1=0:=fixed _ (sub hp)
  obtain ⟨k,f,fp,fl,co⟩:=component_marks cl fixed upper sub mod
  choose h hp hl exc using fun j=>small_separator mod.closed fixA (closed j) mod.codim.1 (small j)
  obtain ⟨q,qA⟩:=mod.irred.1
  obtain ⟨P⟩:=presentation_of_normalization (affine A) (chart_prime_gen mod _) ⟨q.2,tmem ⟨q,qA,rfl⟩,mod.closed.1 _ qA⟩
    ((chart_lower mod.closed _).mpr mod.codim.1) (fun high=>mod.codim.2 ((chart_lower mod.closed _).mp high))
  let T:=Fin k ⊕ J ⊕ Unit
  let F:T→Vec n→ℂ:=Sum.elim f (Sum.elim h (fun _=>tests P (.inr (.inr ()))))
  have poly(i:T):Poly (F i):=by rcases i with i|i|i;exacts [fp i,hp i,tests_poly P (.inr (.inr ()))]
  have live(i:T):∃p∈A,F i p.2≠0:=by rcases i with i|i|i;exacts [fl i,hl i,tests_live mod P (.inr (.inr ()))]
  obtain ⟨g,an,re,gate⟩:=cloud.normal_marked N mod fixA F poly live r
  let p:Vec n:=expo (g 0)
  let G:=expo∘g
  have aa:AnalyticAt ℂ G 0:=(expo_analytic _).comp an
  let K:=extendReal N.toLinearMap
  have left:(fun x=>K (g x-g 0))=ᶠ[𝓝 0]id:=gate.mono (fun _ h=>h.2.2)
  have dK:K.comp (fderiv ℂ g 0)=ContinuousLinearMap.id ℂ (Vec d):=
    (K.hasFDerivAt.comp 0 (an.differentiableAt.hasFDerivAt.sub_const _)).unique ((hasFDerivAt_id _).congr_of_eventuallyEq left)
  have ig:Function.Injective (fderiv ℂ g 0):=by
    intro u v e;exact (DFunLike.congr_fun dK u).symm.trans ((congrArg K e).trans (DFunLike.congr_fun dK v))
  have iG:Function.Injective (fderiv ℂ G 0):=by
    rw [show fderiv ℂ G 0=(fderiv ℂ expo (g 0)).comp (fderiv ℂ g 0) from fderiv_comp 0 (expo_analytic _).differentiableAt an.differentiableAt]
    exact (expo_inj_diff _).comp ig
  have nz:eval (P.projection p) P.L≠0:=gate.self_of_nhds.2.1 (.inr (.inr ()))
  have inA:∀ᶠz in 𝓝 (0:Vec d),G z∈affine A:=gate.mono (fun z hz=>tmem ⟨(0,G z),hz.1,rfl⟩)
  obtain ⟨s,cs,sv,ort⟩:=P.exhaust_germ aa iG inA nz
  have near(j:Fin k):∀ᶠy in 𝓝 p,f j y≠0:=by
    obtain ⟨Q,eq⟩:=as_polynomial (fp j)
    have a:ContinuousAt (f j) p:=by rw [funext eq];exact (polynomial_analytic Q p).continuousAt
    exact a.eventually_ne (gate.self_of_nhds.2.1 (.inl j))
  refine ⟨⟨g,an,re,gate.mono (fun z hz=>⟨sub hz.1,fun j hit=>hz.2.1 (.inr (.inl j)) (exc j _ hit),hz.2.2⟩),s,cs,sv,?_⟩⟩
  filter_upwards [ort,eventually_all.mpr near] with y full good wy
  exact full (co _ wy good)

end EAC.ResultI.Phase15
end


