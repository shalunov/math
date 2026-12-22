module
public import StrictRelativeNormalization15
public import Mathlib.Algebra.Polynomial.Lifts
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {K H J:Type} [Field K] [Field H] [Algebra K H] [Fintype J]
def scalarSlots (P:MvPolynomial J K):Finset K:=P.support.image P.coeff

theorem eval_in_adjoin {A:Type} [CommRing A] [Algebra A K] [Algebra A H] [IsScalarTower A K H]
    (v:J→H) (P:MvPolynomial J K) (lift:∀j∈scalarSlots P,j∈range (algebraMap A K)) :
    aeval v P∈adjoin A (range v) := by
  let T:=adjoin A (range v)
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq']
  apply T.sum_mem
  intro s mem
  apply T.mul_mem
  · obtain ⟨a,eq⟩:=lift _ (Finset.mem_image_of_mem P.coeff mem)
    rw [←eq,←IsScalarTower.algebraMap_apply]; exact T.algebraMap_mem a
  · exact T.prod_mem (fun i _=>T.pow_mem (subset_adjoin (mem_range_self i)) _)

/-- Relative integral normalization, spread across every admissible coefficient subring
containing one fixed finite subset of the function field. -/
theorem spread_normalization (z:J→H) :
    ∃d,∃w:Fin d→H,AlgebraicIndependent K w ∧ ∃C:Finset K,
    ∀(A:Type) [CommRing A] [Algebra A K] [Algebra A H] [IsScalarTower A K H],
    (∀c∈C,c∈range (algebraMap A K)) →
    (∀j,w j∈adjoin A (range z)) ∧ (∀i,IsIntegral (adjoin A (range w)) (z i)) := by
  obtain ⟨d,w,iw,expr,rel⟩:=generic_normalization_data (K:=K) z
  choose U eu using expr
  choose F mon zero using rel
  let E:=Finset.univ.biUnion (fun j=>scalarSlots (U j))
  let C:=Finset.univ.biUnion (fun i=> (F i).support.biUnion (fun k=>scalarSlots ((F i).coeff k)))
  refine ⟨d,w,iw,E∪C,fun A _ _ _ _ lift=>⟨fun j=>?_,fun i=>?_⟩⟩
  · rw [←eu j]
    exact eval_in_adjoin _ _ (fun c hc=>lift _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hc⟩)))
  · let T:=adjoin A (range w)
    let p:=(F i).map (aeval w).toRingHom
    have lc:p∈Polynomial.lifts T.val.toRingHom := by
      apply (Polynomial.lifts_iff_coeff_lifts _).mpr
      intro k
      have inT:aeval w ((F i).coeff k)∈T := by
        by_cases hk:k∈(F i).support
        · exact eval_in_adjoin _ _ (fun c hc=>lift _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k,hk,hc⟩⟩)))
        · simp [Polynomial.notMem_support_iff.mp hk]
      exact ⟨⟨_,inT⟩,(Polynomial.coeff_map (p:=F i) (aeval w).toRingHom k).symm⟩
    obtain ⟨Q,eq⟩:=(Polynomial.mem_lifts _).mp lc
    have monQ : (Q.map T.val.toRingHom).Monic:=eq ▸ (show p.Monic from (mon i).map _)
    refine ⟨Q,Polynomial.monic_of_injective (f:=T.val.toRingHom) T.subtype_injective monQ,?_⟩
    change Q.eval₂ T.val.toRingHom (z i)=0
    rw [←Polynomial.eval_map,eq,Polynomial.eval_map]
    exact zero i
end EAC.ResultI.Return14
end
