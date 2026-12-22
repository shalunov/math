module
public import StrictMonicPreparation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy

/-- Every nonzero complex multivariate polynomial admits genuine local
monomialization with the full proper-germ covering property in every dimension,
without invoking resolution of singularities. -/
theorem polynomial_preparation (d:ℕ) (P:BP d) (np:P≠0) (p:Vec d):Prep (polyfn P) p:=by
  induction d with
  | zero=>
    have nz:polyfn P p≠0:=by
      intro e;apply np;apply MvPolynomial.funext;intro v
      rw [show v=p from Subsingleton.elim ..,map_zero];exact e
    intro I F x hx
    refine ⟨id,Subsingleton.elim ..,analyticAt_id,mon_unit (polynomial_analytic P _) ?_,x,?_,EventuallyEq.rfl⟩
    · change polyfn P 0≠0;exact (show (0:Vec 0)=p from Subsingleton.elim ..) ▸ nz
    simpa only [show p=0 from Subsingleton.elim ..] using hx
  | succ d rec=>
    obtain ⟨A,B,aA,aB,inv,Q,mQ,u,uu,eq⟩:=monic_model P np
    have major:=monic_over Q mQ (B p) (fun L nL=>rec L nL _)
    intro I F x tx
    obtain ⟨h,zero,ah,mono,v,vt,ev⟩:=major I F (B∘x) ((aB p).continuousAt.tendsto.comp tx)
    let y:=A∘h
    have y0:y 0=p:=(congrArg A zero).trans (inv p)
    have ay:AnalyticAt ℂ y 0:=(aA _).comp ah
    let rate (t:Vec (d+1)):=polyfn u (Fin.tail (h t))
    have ar:AnalyticAt ℂ rate 0:=(polynomial_analytic u _).comp ((tail_an _).comp ah)
    have nr:rate 0≠0:=(uu.map (MvPolynomial.eval (Fin.tail (h 0)))).ne_zero
    refine ⟨y,y0,ay,mon_congr (Eventually.of_forall fun z=>eq (h z)) (mon_mul (mon_unit ar nr) mono),v,vt,?_⟩
    filter_upwards [ev] with i ei;change h (v i)=B (x i) at ei;change A (h (v i))=x i;rw [ei,inv]

def Patch {d:ℕ} (P:BP d) (p:Vec d):= {h:Vec d→Vec d//h 0=p ∧ AnalyticAt ℂ h 0 ∧ IsMonomial (polyfn P∘h)}

/-- Finitely many of the resolving analytic charts cover a whole Euclidean
neighborhood, even after arbitrary independent shrinking of their source
neighborhoods. In particular this is not just arc-by-arc preparation. -/
theorem finite_resolution {d:ℕ} (P:BP d) (np:P≠0) (p:Vec d)
    (U:Patch P p→Set (Vec d)) (localU:∀i,U i∈𝓝 0):
    ∃T:Finset (Patch P p),(⋃i∈T,i.1 '' U i)∈𝓝 p:=by
  apply proper_germs_finite p 0 (fun i:Patch P p=>i.1) _ U localU
  intro F fp
  obtain ⟨h,h0,ah,m,v,vt,id⟩:=polynomial_preparation d P np p (Vec d) F _root_.id fp
  exact ⟨⟨h,h0,ah,m⟩,v,vt,id⟩
end EAC.ResultI.Toric16.Blow
end
