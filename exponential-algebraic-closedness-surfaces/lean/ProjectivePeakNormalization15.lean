module
public import ProjectivePhysicalPoles15
public import WeightedNormalizedEmbedding15
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
@[expose] public section
noncomputable section
open Set
open scoped nonZeroDivisors
namespace EAC.ResultI.Pivot15
open Weighted15
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
/-- Minimality at the genuine Cartier boundary downstairs forces a minimal
component of the very same principal cut after finite normalization. -/
theorem normalized_peak (s:A) (ns:s≠0) (P:Ideal A) (min:P∈(Ideal.span {s}).minimalPrimes):
    let N:=integralClosure A (FractionRing A)
    ∃Q:Ideal N, ∃hp:Q.IsPrime,Q.comap (algebraMap A N)=P ∧
      Q∈(Ideal.span {algebraMap A N s}).minimalPrimes ∧ Q.height=1 ∧
      IsDiscreteValuationRing (Localization.AtPrime Q) := by
  classical
  let N:=integralClosure A (FractionRing A)
  let f:=algebraMap A N
  have inj:Function.Injective f:=fun x y e=>(IsFractionRing.injective A (FractionRing A)) (congrArg Subtype.val e)
  letI:P.IsPrime:=min.1.1
  obtain ⟨T,_,pr,cm⟩:=Ideal.exists_ideal_over_prime_of_isIntegral P (⊥:Ideal N)
    (by rw [Ideal.under,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp inj];exact bot_le)
  letI:T.IsPrime:=pr
  have st:f s∈T:=by
    change s∈T.under A;rw [cm];exact min.1.2 (Ideal.mem_span_singleton_self s)
  obtain ⟨Q,mq,qt⟩:=Ideal.exists_minimalPrimes_le ((T.span_singleton_le_iff_mem).mpr st)
  letI:Q.IsPrime:=mq.1.1
  have hp:Q.comap f=P:=by
    apply le_antisymm ((Ideal.comap_mono qt).trans (le_of_eq cm))
    apply min.2 ⟨inferInstance,?_⟩ ((Ideal.comap_mono qt).trans (le_of_eq cm))
    exact (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr) (mq.1.2 (Ideal.mem_span_singleton_self _))
  obtain ⟨_,nr,cl⟩:=finite_affine_normalization ℂ A
  letI:IsNoetherianRing N:=nr
  letI:IsIntegrallyClosed N:=cl
  have nz:f s≠0:=fun e=>ns (inj (e.trans (map_zero _).symm))
  have H:Q.height=1:=le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ mq)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr nz)).trans
      (Ideal.height_mono mq.1.2))
  exact ⟨Q,inferInstance,hp,mq,H,normalized_local_isDVR Q H⟩
end EAC.ResultI.Pivot15
end
