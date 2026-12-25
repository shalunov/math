import IUPrinted15121ActualInfiniteCoefficientBasisCardinalByClopenFibers
import Mathlib.Data.Finset.Union

open Set Module
open scoped BigOperators Cardinal

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u
noncomputable section

variable {X : Type u} [TopologicalSpace X] {J : Type u} {e : ℕ}

abbrev Factor (i : e.primeFactors) := ZMod ((i : ℕ) ^ e.factorization i)

private theorem crtComponent_smul (he : e ≠ 0) (i : e.primeFactors)
    (r : ZMod e) (f : LocallyConstant X (ZMod e)) :
    lcChineseRemainder he (r • f) i = ZMod.equivPi e he r i • lcChineseRemainder he f i := by
  apply LocallyConstant.ext
  intro x
  exact congrFun (map_mul (ZMod.equivPi e he) r (f x)) i

private def assembledVectors (he : e ≠ 0)
    (b : ∀ i : e.primeFactors, Basis J (Factor i) (LocallyConstant X (Factor i)))
    (j : J) : LocallyConstant X (ZMod e) :=
  (lcChineseRemainder he).symm (fun i => b i j)

/-- The precise synchronized CRT basis. The spanning proof uses the
finite union of the actual supports of the per-factor representations. -/
def crtBasis (he : e ≠ 0)
    (b : ∀ i : e.primeFactors, Basis J (Factor i) (LocallyConstant X (Factor i))) :
    Basis J (ZMod e) (LocallyConstant X (ZMod e)) := by
  classical
  let v := assembledVectors he b
  let lc := lcChineseRemainder (X := X) he
  have hv (j : J) (i : e.primeFactors) : lcChineseRemainder he (v j) i = b i j :=
    congrFun (lc.apply_symm_apply (fun i => b i j)) i
  have hComb (s : Finset J) (c : J → ZMod e) (i : e.primeFactors) :
      lc (∑ j ∈ s, c j • v j) i = ∑ j ∈ s, ZMod.equivPi e he (c j) i • b i j := by
    change lcChineseRemainder he (∑ j ∈ s, c j • v j) i = _
    simp only [map_sum,Finset.sum_apply,crtComponent_smul,hv]
  refine Basis.mk (v := v) (linearIndependent_iff'.2 ?_) ?_
  · intro s c eq j hj
    apply (ZMod.equivPi e he).injective
    funext i
    have heq : (∑ j ∈ s, ZMod.equivPi e he (c j) i • b i j) = 0 := by
      rw [← hComb,eq]
      exact congrFun (map_zero lc) i
    exact ((linearIndependent_iff'.1 (b i).linearIndependent) s _ heq j hj).trans
      (congrFun (map_zero (ZMod.equivPi e he)) i).symm
  · intro f _
    let c (i : e.primeFactors) := (b i).repr (lc f i)
    let r (j : J) : ZMod e := (ZMod.equivPi e he).symm (fun i => c i j)
    let s : Finset J := Finset.univ.biUnion (fun i => (c i).support)
    have hs (i : e.primeFactors) : (c i).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun i => (c i).support) (Finset.mem_univ i)
    have hr (j : J) (i : e.primeFactors) : ZMod.equivPi e he (r j) i = c i j :=
      congrFun ((ZMod.equivPi e he).apply_symm_apply (fun i => c i j)) i
    have hf : (∑ j ∈ s, r j • v j) = f := by
      apply lc.injective
      funext i
      rw [hComb]
      simp only [hr]
      have small : (∑ j ∈ (c i).support, c i j • b i j) = lc f i := by
        simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using (b i).linearCombination_repr (lc f i)
      have expand : (∑ j ∈ (c i).support, c i j • b i j) = ∑ j ∈ s, c i j • b i j :=
        Finset.sum_subset (hs i) (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj,zero_smul])
      exact expand.symm.trans small
    rw [← hf]
    exact (Submodule.span (ZMod e) (Set.range v)).sum_mem
      fun j _ => (Submodule.span (ZMod e) (Set.range v)).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

theorem crtBasis_at_one (he : e ≠ 0)
    (b : ∀ i : e.primeFactors, Basis J (Factor i) (LocallyConstant X (Factor i)))
    (j : J) (h : ∀ i, b i j = 1) : crtBasis he b j = 1 := by
  classical
  have hv : crtBasis he b j = assembledVectors he b j := by rw [crtBasis,Basis.mk_apply]
  rw [hv]
  change (lcChineseRemainder he).symm (fun i => b i j) = 1
  rw [show (fun i => b i j) = 1 from funext h,map_one]

theorem infinite_boolean_coefficient_basis_at_top {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (hB : Cardinal.aleph0 ≤ #B) (he : e ≠ 0) :
    ∃ b : Basis B (ZMod e) (LocallyConstant (StonePoint B) (ZMod e)), b ⊤ = 1 := by
  classical
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  let _ : Nonempty (StonePoint B) := ⟨p⟩
  have factors (i : e.primeFactors) :
      ∃ b : Basis B (Factor i) (LocallyConstant (StonePoint B) (Factor i)), b ⊤ = 1 := by
    have hp := Nat.prime_of_mem_primeFactors i.property
    have ha := hp.factorization_pos_of_dvd he (Nat.dvd_of_mem_primeFactors i.property)
    obtain ⟨J,b,j,hj⟩ := exists_primePower_basis_with_one (X := StonePoint B) hp ha
    let _ : NeZero ((i : ℕ) ^ e.factorization i) := ⟨(pow_pos hp.pos _).ne'⟩
    have hnon : Nontrivial (Factor i) := ZMod.nontrivial_iff.2
      (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt ha)))
    let _ : Nontrivial (Factor i) := hnon
    have hJ : #J = #B := coefficient_basis_card_eq_infinite (Factor i) hB b
    obtain ⟨q⟩ := Cardinal.eq.1 hJ
    let q' : J ≃ B := q.trans (Equiv.swap (q j) ⊤)
    have hq : q'.symm ⊤ = j := by
      apply q'.injective
      simp [q']
    exact ⟨b.reindex q',by rw [Basis.reindex_apply,hq,hj]⟩
  let basis (i : e.primeFactors) := Classical.choose (factors i)
  exact ⟨crtBasis he basis,crtBasis_at_one he basis ⊤ (fun i => Classical.choose_spec (factors i))⟩

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.crtBasis_at_one
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.infinite_boolean_coefficient_basis_at_top
