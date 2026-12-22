module
public import StrictActualBlockDisplay16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {k:ℕ}
theorem integral_inj (C:Rows m n)(ci:Indep C):Function.Injective C.vecMul:=by
  let f:=Int.castRingHom ℂ
  let J:=C.map f
  have sur:Function.Surjective J.mulVec:=complex_surj ci
  obtain ⟨D,inv⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  intro a b h
  have e:(f ∘ a) ᵥ* J=(f ∘ b) ᵥ* J:=funext (fun j=>(f.map_vecMul C a j).symm.trans ((congrArg f (congrFun h j)).trans (f.map_vecMul C b j)))
  have eq:=congrArg (fun v=>v ᵥ* D) e
  change ((f ∘ a) ᵥ* J) ᵥ* D=((f ∘ b) ᵥ* J) ᵥ* D at eq
  simp only [Matrix.vecMul_vecMul,inv,Matrix.vecMul_one] at eq
  funext i;exact Int.cast_injective (α:=ℂ) (congrFun eq i)

theorem rel_single (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(t:Row m)(c:slowField q A):
    relativeEval hq hc A C (single t c)=(c:totalField q)*genericMon q (t ᵥ* C):=by
  simp only [relativeEval,lift_single,Algebra.smul_def]
  exact congrArg (fun z=>(c:totalField q)*z) (genericMon_comp hq hc C (fun _:Fin 1=>t) 0).symm

theorem rel_coset (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(U:Rows r m)(F:LaurentRing (slowField q A) r):
    relativeEval hq hc A C (coset U.vecMulLinear.toAddMonoidHom 1 F)=relativeEval hq hc A (U*C) F:=by
  have de:(∑t∈F.coeff.support,single t (F.coeff t))=F:=sum_coeff_single F
  conv_lhs => rw [←de,map_sum,map_sum]
  conv_rhs => rw [←de,map_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [coset_single];simp only [MonoidHom.one_apply,Units.val_one,mul_one,rel_single]
  change _*genericMon q ((t ᵥ* U) ᵥ* C)=_*genericMon q (t ᵥ* (U*C))
  rw [Matrix.vecMul_vecMul]

theorem no_full_with_relation (hq:Generic V q)(sf:Surface V)(C:Rows m n)
    (F:LaurentRing (slowField q (noneRows n)) m)(ne:F≠0)(z:relativeEval hq sf.1.1 (noneRows n) C F=0):
    ¬AtLeast V (EAC.joint C) (m+2):=by
  rintro ⟨u,hu⟩
  let φ:=(relativeEval hq sf.1.1 (noneRows n) C).restrictScalars ℂ
  let U:Rows m m:=1
  let θ:=coset U.vecMulLinear.toAddMonoidHom (1:Multiplicative (Row m)→*(slowField q (noneRows n))ˣ)
  choose x he using partial_lifts hq sf.1.1 C U
  have alg:AlgebraicIndependent ℂ (φ ∘ (θ ∘ x ∘ u)):=by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun i=>((relativeEval hq sf.1.1 (noneRows n) C (θ (x (u i)))):K))
    have eq: (fun i=>((relativeEval hq sf.1.1 (noneRows n) C (θ (x (u i)))):K))=(fun i=>q (fun p=>EAC.joint C p (u i))):=by
      funext i;have v:=he (u i);rw [show U*C=C from Matrix.one_mul C] at v;exact v
    rw [eq];exact joint_independent hq sf.1.1 C u hu
  have ub:=(independent_kernel φ _ alg ne z).cardinalMk_le_trdeg
  rw [mk_option,mk_fin,laurent_tower,empty_rank hq sf] at ub
  have : m+2+1≤2+m:=by exact_mod_cast ub
  omega

theorem enlarged_rank (hq:Generic V q)(sf:Surface V){R:Point n→Prop}{W:Set (Point n)}
    (M:FiberModel V R W)(A:Rows k n)(ai:Indep A)(kp:0<k)(kn:k<n)(D:Rows m k)
    (di:Function.Injective D.vecMul)(F:LaurentRing (slowField q (noneRows n)) m)
    (ne:F≠0)(fz:relativeEval hq sf.1.1 (noneRows n) (D*A) F=0):
    AtLeast V (EAC.joint A) (k+1) ∧ ¬AtLeast V (EAC.joint A) (k+2):=by
  have lo:=(M.ranks k A (k-1)).mp (M.defect k kp kn A ai)
  rw [show k-1+2=k+1 by omega] at lo
  exact ⟨lo,no_full_with_relation hq sf A _ (coset_nonzero _ 1 ne di.injOn)
    ((rel_coset hq sf.1.1 (noneRows n) A D F).trans fz)⟩
end EAC.ResultI.Weighted15.Block16
end
