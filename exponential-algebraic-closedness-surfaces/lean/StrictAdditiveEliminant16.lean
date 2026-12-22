module
public import StrictRelativeTupleRank16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem partial_lifts (hq:Generic V q)(hc:ClosedG V)(C:Rows m n)(U:Rows r m):
    let ψ:=(relativeEval hq hc (noneRows n) C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
    ∀i:Fin n⊕Fin r,∃x:LaurentRing (slowField q (noneRows n)) r,(ψ x:K)=q (fun p=>EAC.joint (U*C) p i):=by
  let ψ:=(relativeEval hq hc (noneRows n) C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
  change ∀i:Fin n⊕Fin r,∃x:LaurentRing (slowField q (noneRows n)) r,(ψ x:K)=q (fun p=>EAC.joint (U*C) p i)
  intro i;cases i with
  | inl j=>
    refine ⟨algebraMap _ _ (slowValue q (noneRows n) (.inl j)),?_⟩
    exact congrArg Subtype.val (ψ.commutes _)
  | inr j=>
    refine ⟨single (standardUnit j) 1,?_⟩
    change (ψ (single (standardUnit j) 1):K)=q (fun p=>chi ((U*C) j) p.2)
    rw [←genericMon_val hq hc];apply congrArg Subtype.val
    change relativeEval hq hc (noneRows n) C (coset U.vecMulLinear.toAddMonoidHom 1 (single (standardUnit j) 1))=_
    rw [coset_single]
    have e:U.vecMulLinear.toAddMonoidHom (standardUnit j)=U j:=Matrix.single_one_vecMul j U
    simp only [MonoidHom.one_apply,Units.val_one,mul_one,e,relativeEval,lift_single,one_smul]
    exact (genericMon_comp hq hc C U j).symm

theorem additive_le (q:(Point n→ℂ)→ₐ[ℂ]K)(C:Rows m n):slowField q (noneRows n) ≤ slowField q C:=by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl j=>exact (slowValue q C (.inl j)).property
  | inr j=>exact j.elim0

theorem partial_image (hq:Generic V q)(hc:ClosedG V)(C:Rows m n)(F:LaurentRing (slowField q (noneRows n)) m):
    relativeEval hq hc (noneRows n) C F∈slowField q C:=by
  change AddMonoidAlgebra.lift _ _ _ _ F∈_
  rw [lift_apply']
  change ∑t∈F.coeff.support,((F.coeff t):totalField q)*(∏j,(genericMon q (C j))^(t j)) ∈ _
  apply (slowField q C).sum_mem;intro t _
  apply (slowField q C).mul_mem (additive_le q C (F.coeff t).property)
  apply (slowField q C).prod_mem;intro j _
  exact ((slowValue q C (.inr j)) ^ (t j)).property

theorem slow_equation (hq:Generic V q)(sf:Surface V)(C:Rows m n)
    (lo:AtLeast V (EAC.joint C) (m+1))(hi:¬AtLeast V (EAC.joint C) (m+2)):
    ∃F:LaurentRing (slowField q (noneRows n)) m,Prime F ∧∀G,relativeEval hq sf.1.1 (noneRows n) C G=0 ↔ F∣G:=by
  let L:=slowField q (noneRows n)
  let S:=LaurentRing L m
  let _ : UniqueFactorizationMonoid S:=laurent_ufd
  let φ:=(relativeEval hq sf.1.1 (noneRows n) C).restrictScalars ℂ
  let U:Rows m m:=1
  let θ:=coset U.vecMulLinear.toAddMonoidHom (1:Multiplicative (Row m)→*Lˣ)
  have deg:Algebra.trdeg ℂ S=((m+1:ℕ):Cardinal)+1:=by
    change Algebra.trdeg ℂ (LaurentRing (slowField q (noneRows n)) m)=_
    rw [laurent_tower,empty_rank hq sf];norm_cast;omega
  obtain ⟨u,hu⟩:=lo
  choose x he using partial_lifts hq sf.1.1 C U
  have alg:AlgebraicIndependent ℂ (φ ∘ (θ ∘ x ∘ u)):=by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun i=>((relativeEval hq sf.1.1 (noneRows n) C (θ (x (u i)))):K))
    have eq: (fun i=>((relativeEval hq sf.1.1 (noneRows n) C (θ (x (u i)))):K))=(fun i=>q (fun p=>EAC.joint C p (u i))):=by
      funext i
      have v:=he (u i)
      rw [show U*C=C from Matrix.one_mul C] at v
      exact v
    rw [eq];exact joint_independent hq sf.1.1 C u hu
  apply single_equation φ _ alg deg.le
  intro inj
  let ψ:=φ.codRestrict (slowField q C).toSubalgebra (partial_image hq sf.1.1 C)
  have bound:=trdeg_le_of_injective ψ (fun a b eq=>inj (congrArg Subtype.val eq))
  change Algebra.trdeg ℂ S ≤ Algebra.trdeg ℂ (slowField q C) at bound
  rw [deg,slowField_degree hq sf.1.1 C ⟨u,hu⟩ hi] at bound
  have : m+1+1≤m+1:=by exact_mod_cast bound
  omega

theorem minimal_full (hq:Generic V q)(sf:Surface V)(C:Rows m n)
    (minimal:∀ r : ℕ, 0 < r → r < m → ∀ U : Rows r m, LinearIndependent ℤ U.row → AtLeast V (EAC.joint (U*C)) (r+2))
    (F:LaurentRing (slowField q (noneRows n)) m)(hF:Irreducible F)(hz:relativeEval hq sf.1.1 (noneRows n) C F=0):
    FullQ (supportDirections F):=by
  by_contra hn
  obtain ⟨r,pos,lt,U,a,ind,supp⟩:=smaller_row_space F hF hn
  obtain ⟨u,hu⟩:=minimal r pos lt U ind
  choose x he using partial_lifts hq sf.1.1 C U
  let ψ:=(relativeEval hq sf.1.1 (noneRows n) C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
  have alg:AlgebraicIndependent ℂ (ψ.restrictScalars ℂ ∘ (x ∘ u)):=by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun i=>(ψ (x (u i)):K))
    have eq: (fun i=>(ψ (x (u i)):K))=(fun i=>q (fun p=>EAC.joint (U*C) p (u i))):=funext (fun i=>he (u i))
    rw [eq];exact joint_independent hq sf.1.1 (U*C) u hu
  have deg:Algebra.trdeg ℂ (slowField q (noneRows n))=((1+1:ℕ):Cardinal):=by simpa using empty_rank hq sf
  have h:=projected_rank_drop _ F hF.ne_zero hz a _ supp deg _ alg
  omega
end EAC.ResultI.Weighted15.Block16
end
