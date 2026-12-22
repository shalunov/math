module
public import StrictProperFinite16
public import StrictActualBoundary16
public import StrictEnlargedCoordinateRing15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open Normal14 StrictCone Return14 Newton EAC.ResultI.Toric16.Cauchy Blow
variable {d n:ℕ} {J:Type} [Fintype J]

structure AffineChart (Y:Set (Vec n)) (M:J→BP n) (d:ℕ) (p:Vec n) where
  g:Vec d→Vec n
  center:g 0=p
  analytic:AnalyticAt ℂ g 0
  into:∀ᶠt in 𝓝 0,g t∈Y
  marks:∀j,IsMonomial (polyfn (M j)∘g)

theorem eval_place {Y:Set (Vec n)} (ω:CoordRing Y→ₐ[ℂ]ℂ) (p:BP n):
    ω (Ideal.Quotient.mk (coordIdeal Y) p)=eval (fun i=>ω (variableAt Y i)) p:=by
  have e:ω.comp (Ideal.Quotient.mkₐ ℂ (coordIdeal Y))=aeval (fun i=>ω (variableAt Y i)):=by ext i;simp [variableAt]
  exact (DFunLike.congr_fun e p).trans (congrFun (aeval_eq_eval _) p)

theorem normalized_atlas {Y:Set (Vec n)} (pr:ClosedPrime Y) (M:J→BP n)
    (pos:∃v∈Y,Torus v) (live:∀j,∃v∈Y,polyfn (M j) v≠0)
    (deg:Algebra.trdeg ℂ (CoordRing Y)=d):
    ∃D:BP n,(∃v∈Y,polyfn D v≠0) ∧ ∀p:Vec n,∀ {I:Type} (F:Ultrafilter I)
      (v:I→Y),Tendsto (fun i=>(v i).val) F (𝓝 p) → (∀ᶠi in F,polyfn D (v i).val≠0) →
      ∃c:AffineChart Y M d p,∃t:I→Vec d,Tendsto t F (𝓝 0) ∧ (c.g∘t)=ᶠ[F]fun i=>(v i).val:=by
  classical
  let S:=CoordRing Y
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  letI : Algebra.FiniteType ℂ S:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  obtain ⟨l,h,hI,hF⟩:=exists_integral_inj_algHom_of_fg ℂ S
  letI : Algebra (BP l) S:=h.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (BP l) S:=IsScalarTower.of_algebraMap_eq fun x=>(h.commutes x).symm
  letI : FaithfulSMul (BP l) S:=(faithfulSMul_iff_algebraMap_injective ..).mpr hI
  letI : Algebra.IsIntegral (BP l) S:=⟨hF⟩
  letI : Algebra.FiniteType (BP l) S:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  letI : Module.Finite (BP l) S:=Algebra.IsIntegral.finite
  obtain ⟨B,hb⟩:=exists_isTranscendenceBasis ℂ (BP l)
  have sz:=hb.cardinalMk_eq_trdeg.symm.trans (hb.algebraMap_comp (A:=S)).cardinalMk_eq_trdeg
  have e:l=d:=by simpa [BP,S,deg] using sz
  subst d
  let q:=Ideal.Quotient.mk (coordIdeal Y)
  let x:Fin n⊕J→S:=Sum.elim (variableAt Y) (fun j=>q (M j))
  have nx:∀j,x j≠0:=by
    rintro (i|j)
    · obtain ⟨v,hv,tv⟩:=pos
      intro e;exact tv i ((atPoint_var Y v hv i).symm.trans ((congrArg (atPoint Y v hv) e).trans (map_zero _)))
    intro e;obtain ⟨v,hv,nv⟩:=live j;exact nv ((Ideal.Quotient.eq_zero_iff_mem.mp e) v hv)
  obtain ⟨D0,nD,charts⟩:=proper_places (d:=l) x nx
  obtain ⟨D,hD⟩:=Ideal.Quotient.mk_surjective (h D0)
  choose P desc using fun i:Fin l=>Ideal.Quotient.mk_surjective (h (X i))
  let b (z:Vec n):Vec l:=fun i=>eval z (P i)
  have bv (z:Vec n):ContinuousAt b z:=continuousAt_pi.mpr fun i=>(polynomial_analytic (P i) _).continuousAt
  have over (z:Y):overPlace (aeval (R:=ℂ) (b z)) (atPoint Y z z.2):=by
    let ω:=atPoint Y z z.2
    have evt:ω.comp h=aeval (b z):=by
      apply MvPolynomial.algHom_ext;intro i;rw [AlgHom.comp_apply,←desc,aeval_X]
      change eval _ _=eval _ _;rfl
    exact fun Q=>DFunLike.congr_fun evt Q
  refine ⟨D,?_,?_⟩
  · by_contra! z
    have eq:q D=0:=Ideal.Quotient.eq_zero_iff_mem.mpr z
    exact nD (hI ((hD.symm.trans eq).trans h.map_zero.symm))
  intro p I F v lim generic
  let w (i:I):=atPoint Y (v i) (v i).2
  have act:∀ᶠ i in F,eval (b (v i)) D0≠0:=by
    filter_upwards [generic] with i nn
    have eq:=over (v i) D0
    change w i (h D0)=eval _ _ at eq
    rw [←hD] at eq
    exact eq ▸ nn
  obtain ⟨B,_,_,G,prop,actual,t,tt,_,lift⟩:=charts (b p) F (fun i=>b (v i)) w ((bv p).tendsto.comp lim) (fun i=>over (v i)) act
  let g (t:Vec l):Vec n:=fun i=>G (.inl i) t
  have ag:AnalyticAt ℂ g 0:=analyticAt_pi_iff.mpr fun i=>(prop (.inl i)).1
  have gt:(g∘t)=ᶠ[F]fun i=>(v i).val:=lift.mono fun i hi=>funext (fun j=>(hi (.inl j)).trans (atPoint_var Y (v i) (v i).2 j))
  have g0:g 0=p:=tendsto_nhds_unique (ag.continuousAt.tendsto.comp tt) (lim.congr' gt.symm)
  have good:∀ᶠs in 𝓝 0,Torus s→g s∈Y ∧ ∀j,polyfn (M j) (g s)=G (.inr j) s:=by
    filter_upwards [actual] with s e ts
    obtain ⟨η,_,real⟩:=e ts
    have eq:g s=fun i=>η (variableAt Y i):=funext fun i=>(real (.inl i)).symm
    rw [eq];exact ⟨coord_place_actual _ pr _,fun j=>(eval_place η (M j)).symm.trans (real (.inr j))⟩
  refine ⟨⟨g,g0,ag,?_,?_⟩,t,tt,gt⟩
  · obtain ⟨T,_,cut⟩:=finite_eqns Y
    have eq (Q:T):∀ᶠs in 𝓝 0,polyfn Q.1 (g s)=0:=by
      apply torus_uniqueness (AnalyticAt.comp (f:=g) (polynomial_analytic Q.1 _) ag) analyticAt_const
      filter_upwards [good] with s e ts;exact (cut (g s)).mp (to_hull (e ts).1) Q.1 Q.2
    filter_upwards [eventually_all.mpr eq] with s hs
    exact pr.2.1 (g s) ((cut _).mpr (fun Q hQ=>hs ⟨Q,hQ⟩))
  intro j
  apply mon_congr _ (prop (.inr j)).2
  apply torus_uniqueness (AnalyticAt.comp (f:=g) (polynomial_analytic (M j) _) ag) (prop (.inr j)).1
  filter_upwards [good] with s e ts;exact (e ts).2 j
end EAC.ResultI.Toric16.FiniteAtlas
end
