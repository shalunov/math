module
public import StrictFullPlaceSection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Normal14
variable {d:ℕ} {K:Type} [Field K] [Algebra ℂ K] [Algebra (BP d) K]
  [IsScalarTower ℂ (BP d) K] [FaithfulSMul (BP d) K]
/-- A single localized coefficient ring and a single nonzero discriminant
serve every base point, including all regular target-phase tori. -/
theorem marked_places {ι:Type} [Fintype ι] (z:ι→K) (alg:∀i,IsAlgebraic (BP d) (z i)):
    ∃S:Subalgebra ℂ K,∃v:ι→S,∃b:Fin d→S,(∀i,(v i:K)=z i)∧
      (∀i,(b i:K)=algebraMap (BP d) K (X i))∧∃D:BP d,D≠0 ∧∀u:Vec d,eval u D≠0→
      ∃g:Vec d→ι→ℂ,AnalyticAt ℂ g u∧∀ᶠ x in 𝓝 u,∃τ:S→ₐ[ℂ]ℂ,(∀i,τ (b i)=x i)∧∀i,τ (v i)=g x i:=by
  classical
  let v0:Fin d⊕ι→K:=Sum.elim (fun i=>algebraMap (BP d) K (X i)) z
  let S:=Algebra.adjoin ℂ (range v0)
  let slot (i:Fin d⊕ι):S:=⟨v0 i,Algebra.subset_adjoin (mem_range_self i)⟩
  let b:Fin d→S:=fun i=>slot (.inl i)
  let f:BP d→ₐ[ℂ]S:=aeval b
  let :Algebra (BP d) S:=f.toRingHom.toAlgebra
  let :IsScalarTower ℂ (BP d) S:=IsScalarTower.of_algebraMap_eq fun c=>(f.commutes c).symm
  have mapEq:S.val.comp f=IsScalarTower.toAlgHom ℂ (BP d) K:=by
    apply MvPolynomial.algHom_ext;intro i;change S.val (aeval b (X i))=algebraMap (BP d) K (X i);rw [aeval_X];rfl
  let :IsScalarTower (BP d) S K:=IsScalarTower.of_algebraMap_eq (fun c=>(DFunLike.congr_fun mapEq c).symm)
  let :FaithfulSMul (BP d) S:=(faithfulSMul_iff_algebraMap_injective ..).mpr (fun c e eq=>FaithfulSMul.algebraMap_injective (BP d) K ((IsScalarTower.algebraMap_apply (BP d) S K c).trans ((congrArg S.val eq).trans (IsScalarTower.algebraMap_apply (BP d) S K e).symm)))
  have gen:Algebra.adjoin ℂ (range slot)=⊤:=by
    apply Subalgebra.map_injective (f:=S.val) Subtype.val_injective
    rw [←Algebra.adjoin_image,Algebra.map_top,Subalgebra.range_val,←range_comp]
    rfl
  have al(i:Fin d⊕ι):IsAlgebraic (BP d) (slot i):=by
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (BP d) S K) (show Function.Injective (IsScalarTower.toAlgHom (BP d) S K) from Subtype.val_injective)).mp
    cases i with
    | inr i=>exact alg i
    | inl i=>exact isAlgebraic_algebraMap (X i)
  obtain ⟨D,dn,sel⟩:=full_place_section slot gen al
  refine ⟨S,fun i=>slot (.inr i),b,fun _=>rfl,fun _=>rfl,D,dn,?_⟩
  intro u hu;obtain ⟨g,an,germ⟩:=sel u hu
  refine ⟨fun x i=>g x (.inr i),AnalyticAt.pi fun i=>(analyticAt_pi_iff.mp an (.inr i)),?_⟩
  filter_upwards [germ] with x h
  obtain ⟨τ,o,eq⟩:=h;refine ⟨τ,fun i=>?_,fun i=>eq (.inr i)⟩
  have base:algebraMap (BP d) S (X i)=b i:=aeval_X _ _
  exact base ▸ (o (X i)).trans (aeval_X _ _)
end EAC.ResultI.Phase15
end
