module
public import WeightedLeafHolSection16
public import StrictGenericRankPoint15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Algebra Module Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Normal14 StrictCone
variable {k:ℕ} {S:Type}[CommRing S][IsDomain S][Algebra ℂ S][Algebra.FiniteType ℂ S]
/-- A genuine nonconstant holomorphic logarithmic arc in a finite affine
algebra of dimension k+1, simultaneously centered away from countably many
algebraic cuts. All ring elements vary holomorphically on the same arc. -/
theorem choose_log_arc {J:Type}[Countable J](h:J→S)(hn:∀j,h j≠0)
    {ι:Type}[Fintype ι](z:ι→S)(gen:Algebra.adjoin ℂ (range z)=⊤)
    (deg:trdeg ℂ S=(k+1:ℕ))(x y:Fin k→S):
    ∃η:ℂ→(S→ₐ[ℂ]ℂ),(∀j,η 0 (h j)≠0) ∧(∀a:S,AnalyticAt ℂ (fun t=>η t a) 0) ∧
      (∃c:S,deriv (fun t=>η t c) 0≠0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ),∀i,η t (y i)*Complex.exp (-(η t (x i)))=η 0 (y i)*Complex.exp (-(η 0 (x i))):=by
  classical
  obtain ⟨d,g,inj,ig⟩:=exists_integral_inj_algHom_of_fg ℂ S
  let _ : Algebra (BP d) S:=g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP d) S:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  let _ : FaithfulSMul (BP d) S:=(faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP d) S:=⟨ig⟩
  obtain ⟨v,vb⟩:=exists_isTranscendenceBasis ℂ (BP d)
  have ve:=vb.algebraMap_comp (A:=S)
  have dim:d=k+1:=by
    have e:(d:Cardinal)=(k+1:ℕ):=by simpa [BP,deg] using vb.cardinalMk_eq_trdeg.symm.trans ve.cardinalMk_eq_trdeg
    exact_mod_cast e
  obtain ⟨a,nz,get⟩:=holomorphic_section (d:=d) z gen
  let cut:Unit⊕J→S:=Sum.elim (fun _=>a) h
  obtain ⟨τ,ok⟩:=countable_base_place (d:=d) cut (fun j=>by cases j <;> first | exact nz | exact hn _)
  obtain ⟨B,ρ,op,con,init,at0,over,hol⟩:=get τ (ok (.inl ()))
  let f(w:Vec d):Vec k:=fun i=>ρ w (y i)*Complex.exp (-(ρ w (x i)))
  have fa:AnalyticOnNhd ℂ f B:=fun w hw=>AnalyticAt.pi (fun i=>(hol _ w hw).mul (((hol _ w hw).neg).cexp))
  obtain ⟨p,hp,ncut,rank⟩:=generic_maximal_rank op con init (fun j w=>ρ w (h j)) (fun j=>hol _) (fun j=>by rw [at0];exact ok (.inr j)) f fa
  have bad:¬Function.Injective (fderiv ℂ f p):=by
    intro hi
    have dimle:=LinearMap.finrank_le_finrank_of_injective (f:=(fderiv ℂ f p).toLinearMap) hi
    have dk:d≤k:=by simpa [Vec] using dimle
    omega
  obtain ⟨γ,an,base,mv,fix⟩:=analytic_arc_of_rank_defect (fa p hp) rank bad
  refine ⟨fun t=>ρ (γ t),fun j=>by change ρ (γ 0) (h j)≠0;rw [base];exact ncut j,fun c=>(hol c p hp).comp_of_eq an base,?_,?_⟩
  · have near:∀ᶠ t in 𝓝 (0:ℂ),γ t∈B:=an.continuousAt.tendsto.eventually (base.symm ▸ op.mem_nhds hp)
    by_contra! allz
    apply mv;funext j
    have e:(fun t=>ρ (γ t) (g (X j)))=ᶠ[𝓝 0] (fun t=>γ t j):=near.mono fun t ht=>(over _ ht _).trans (aeval_X _ _)
    have dj:=allz (g (X j))
    rw [e.deriv_eq] at dj
    have has:HasDerivAt (fun t=>γ t j) (deriv γ 0 j) 0:=((ContinuousLinearMap.proj j:Vec d→L[ℂ]ℂ).hasFDerivAt.comp_hasDerivAt 0 an.differentiableAt.hasDerivAt)
    exact has.deriv.symm.trans dj
  · filter_upwards [fix] with t ht i;exact (congrFun ht i).trans (congrArg (fun u=>f u i) base).symm
end EAC.ResultI.Weighted15.Leaf16
end
