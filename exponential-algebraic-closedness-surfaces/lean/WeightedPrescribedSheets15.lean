module
public import WeightedPrescribedPlace15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] {d:ℕ}
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]

/-- Simultaneously exhaustive finite analytic inverse banks for a prescribed
generically finite map. The polynomial base map need not be finite, proper
or a Noether normalization; escaping branches are accounted for by D. -/
theorem algebraic_full_sheets {ι:Type} [Fintype ι] (s:ι→S) (gen:Algebra.adjoin ℂ (range s)=⊤)
    (alg:∀i,IsAlgebraic (BP d) (s i)):
    ∃D:BP d,D≠0 ∧ ∀u:Vec d,eval u D≠0→∃(J:Finset ℂ) (g:↥J→Vec d→ι→ℂ),∀ᶠ v in 𝓝 u,
      (∀i,AnalyticAt ℂ (g i) v) ∧ Function.Injective (fun i=>g i v) ∧
      (∀i,∃τ:S→ₐ[ℂ]ℂ,overPlace (aeval v) τ ∧ ∀k,τ (s k)=g i v k) ∧
      ∀τ:S→ₐ[ℂ]ℂ,overPlace (aeval v) τ→∃i,∀k,τ (s k)=g i v k:=by
  choose c cn integ using fun i=>(alg i).exists_integral_multiple
  let T:=Algebra.adjoin (BP d) (range (fun i=>c i • s i))
  let z (i:ι):T:=⟨c i • s i,Algebra.subset_adjoin (mem_range_self i)⟩
  letI:Module.Finite (BP d) T:=Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range _) (by rintro _ ⟨i,rfl⟩;exact integ i)
  letI:Algebra.FiniteType ℂ T:=Algebra.FiniteType.trans (inferInstance:Algebra.FiniteType ℂ (BP d)) (inferInstance:Algebra.FiniteType (BP d) T)
  letI:FaithfulSMul (BP d) T:=(faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ e=>FaithfulSMul.algebraMap_injective (BP d) S (congrArg ((↑):T→S) e)
  obtain ⟨Y,fg⟩:=(inferInstance:Algebra.FiniteType ℂ T).out
  let U:=Y∪Finset.univ.image z
  let w:=fun x:↥U=>(x:T)
  have wg:Algebra.adjoin ℂ (range w)=⊤:=by
    apply top_unique;rw [←fg];apply Algebra.adjoin_mono;intro x hx;exact ⟨⟨x,Finset.mem_union_left _ hx⟩,rfl⟩
  let sel (i:ι):↥U:=⟨z i,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)⟩
  obtain ⟨D,dn,cover⟩:=normalized_full_sheets (d:=d) w wg
  refine ⟨D*∏i,c i,mul_ne_zero dn (Finset.prod_ne_zero_iff.mpr fun i _=>cn i),fun u hu=>?_⟩
  have good:eval u D*∏i,eval u (c i)≠0:=by simpa only [map_mul,map_prod] using hu
  have nz (i):eval u (c i)≠0:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul good) i (Finset.mem_univ _)
  obtain ⟨J,h,localh⟩:=cover u (left_ne_zero_of_mul good)
  let g:=fun (a:J) v k=>h a v (sel k)/eval v (c k)
  refine ⟨J,g,?_⟩
  filter_upwards [localh,eventually_all.mpr (fun i=>(c i).continuous_eval.continuousAt.eventually_ne (nz i))] with v hv cv
  obtain ⟨an,inj,vals,exh⟩:=hv
  choose σ over sv using vals
  choose τ ot res out using fun i=>denominator_place s gen c T z (fun _=>rfl) (σ i) v (over i) cv
  have obs i k:τ i (s k)=g i v k:=(out i k).trans (congrArg (fun a=>a/eval v (c k)) (sv i (sel k)))
  refine ⟨fun i=>AnalyticAt.pi fun k=>((analyticAt_pi_iff.mp (an i)) (sel k)).div (StrictCone.polynomial_analytic _ _) (cv k),?_,fun i=>⟨τ i,ot i,obs i⟩,?_⟩
  · intro i j same;apply inj;funext x
    have eq:τ i=τ j:=by
      apply AlgHom.ext_of_adjoin_eq_top gen;rintro _ ⟨k,rfl⟩;exact (obs i k).trans ((congrFun same k).trans (obs j k).symm)
    exact (sv i x).symm.trans ((res i (w x)).symm.trans (eq ▸ (res j (w x)).trans (sv j x)))
  intro ω ow
  let ω':T→ₐ[ℂ]ℂ:=ω.comp (T.val.restrictScalars ℂ)
  obtain ⟨j,hj⟩:=exh ω' (fun t=>ow t)
  refine ⟨j,fun k=>(eq_div_iff (cv k)).mpr ?_⟩
  have wval:ω' (z k)=h j v (sel k):=hj (sel k)
  rw [←wval];change ω (s k)*eval v (c k)=ω (c k • s k)
  rw [Algebra.smul_def,map_mul,ow,mul_comm];rfl
end EAC.ResultI.Weighted15
end
