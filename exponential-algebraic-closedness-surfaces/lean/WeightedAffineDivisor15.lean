module
public import WeightedNormalizedEmbedding15
public import WeightedScaledCrossing15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L R:Type} [Field K] [Field L] [CharZero K] [Algebra K L]
  [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
set_option linter.style.haveILetI false

/-- The actual normalization and the actual localized divisor above the
center. Its one uniformizer is the physical t, and it computes the orders
of every regular function, not just a prescribed finite list. -/
theorem affine_branch_divisor {d:ℕ} (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) (t:R) (ord:(φ t).orderTop=1) (z:Fin d→R)
    (ind:AlgebraicIndependent K (fun i=>(φ (z i)).coeff 0))
    (bound:∀m (v:Fin m→FractionRing R),AlgebraicIndependent K v→m≤d+1) :
    let ψ:=normEmbedding φ inj
    let regN:=norm_regular φ inj reg
    let θ:=branchResidue ψ regN
    let P:=RingHom.ker (branchResidue φ reg).toRingHom
    let Q:=RingHom.ker θ.toRingHom
    letI : Q.IsPrime:=RingHom.ker_isPrime _
    let ι:=normInclude (K:=K) (R:=R)
    P∈(Ideal.span {t}).minimalPrimes ∧ Ideal.comap ι.toRingHom Q=P ∧
    Q∈(Ideal.span {ι t}).minimalPrimes ∧ Q.height=1 ∧
    ∃ _h:IsDiscreteValuationRing (Localization.AtPrime Q),
      Irreducible (algebraMap (NormRing K R) (Localization.AtPrime Q) (ι t)) ∧
      ∃ f:Localization.AtPrime Q→+*HahnSeries ℤ L, Function.Injective f ∧
        (∀ a:R, f (algebraMap (NormRing K R) _ (ι a))=φ a) ∧
        ∀ x, x≠0 → ∃m:ℕ, IsDiscreteValuationRing.addVal (Localization.AtPrime Q) x=m ∧
          (f x).orderTop=((m:ℤ):WithTop ℤ) := by
  classical
  let ψ:=normEmbedding φ inj
  let regN:=norm_regular φ inj reg
  let ι:=normInclude (K:=K) (R:=R)
  have ok (a:R):ψ (ι a)=φ a := norm_agrees φ inj a
  let iR:=IsScalarTower.toAlgHom K R (FractionRing R)
  have bd (m:ℕ) (v:Fin m→R) (h:AlgebraicIndependent K v) : m≤d+1 :=
    bound m _ (h.map' (show Function.Injective iR from IsFractionRing.injective _ _))
  refine ⟨(actual_branch_center φ reg t ord z ind bd).1,?_,?_⟩
  · ext a; change (ψ (ι a)).coeff 0=0 ↔ (φ a).coeff 0=0
    rw [ok]
  obtain ⟨_,nr,cl⟩:=finite_affine_normalization K R
  letI : IsNoetherianRing (NormRing K R) :=nr
  letI : IsIntegrallyClosed (NormRing K R) :=cl
  have no : (ψ (ι t)).orderTop=1 := (ok t) ▸ ord
  have ni : AlgebraicIndependent K (fun i=>(ψ ((ι ∘ z) i)).coeff 0) := by
    simpa only [Function.comp_apply,ok] using ind
  have nb (m:ℕ) (v:Fin m→NormRing K R) (h:AlgebraicIndependent K v) : m≤d+1 :=
    bound m _ (h.map' (show Function.Injective (normalizationOver K R).val from Subtype.val_injective))
  obtain ⟨component,dvr,ir,f,fi,eq,all⟩:=actual_DVR ψ (norm_embed_injective φ inj)
    regN (ι t) no (ι∘z) ni nb
  have h:= (actual_branch_center ψ regN (ι t) no (ι∘z) ni nb).2
  exact ⟨component,h,dvr,ir,f,fi,fun a=>(eq _).trans (ok a),all⟩

end EAC.ResultI.Weighted15
end
