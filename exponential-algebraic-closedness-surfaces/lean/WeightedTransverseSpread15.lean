module
public import WeightedTransverseEtale15
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.BaseChange
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set Algebra
open scoped nonZeroDivisors TensorProduct
namespace EAC.ResultI.Weighted15

private theorem atPrime_eq {R S:Type} [CommRing R] [CommRing S] [Algebra R S]
    {p q:Ideal R} [p.IsPrime] [q.IsPrime] (e:p=q) [IsLocalization.AtPrime S p] :
    IsLocalization.AtPrime S q := by subst q;infer_instance

/-- At a prime over a divisorial base prime the local base is Dedekind,
so torsion-freeness suffices for flatness after generic base change.
The resulting étale principal open is in the ORIGINAL total chart. -/
theorem spread_total_etale {B A:Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A]
    [Algebra B A] [Algebra.FinitePresentation B A] (inj:Function.Injective (algebraMap B A))
    (Q:Ideal A) [Q.IsPrime] [Algebra.IsUnramifiedAt B Q]
    [IsDedekindDomain (Localization.AtPrime (Q.under B))] :
    ∃f:A,f∉Q ∧ Algebra.Etale B (Localization.Away f) := by
  let p:=Q.under B
  let D:=Localization.AtPrime p
  let M:=algebraMapSubmonoid A p.primeCompl
  let T:=Localization M
  let q:=Q.map (algebraMap A T)
  have dj : Disjoint (M:Set A) (Q:Set A):=Ideal.disjoint_primeCompl_of_liesOver Q p
  letI : q.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M T Q inferInstance dj
  have eq:q.under A=Q:=IsLocalization.under_map_of_isPrime_disjoint M T inferInstance dj
  letI : IsLocalization.AtPrime (Localization.AtPrime q) Q:=by
    exact atPrime_eq eq
  let e:Localization.AtPrime Q ≃ₐ[B] Localization.AtPrime q:=
    (IsLocalization.algEquiv Q.primeCompl _ _).restrictScalars B
  letI : Algebra.FormallyUnramified B (Localization.AtPrime q):=
    (Algebra.FormallyUnramified.iff_of_equiv e).mp inferInstance
  letI : Algebra.IsUnramifiedAt D q:=Algebra.FormallyUnramified.of_restrictScalars B D _
  letI : Algebra.IsPushout B D A T := .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
  letI : Algebra.FinitePresentation D T := .equiv (Algebra.IsPushout.equiv B D A T)
  have dn: M≤nonZeroDivisors A:=by
    rintro _ ⟨b,hb,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e=>hb ((inj (e.trans (map_zero _).symm)) ▸ p.zero_mem))
  letI : IsDomain T:=IsLocalization.isDomain_of_le_nonZeroDivisors T dn
  have db:Function.Injective (algebraMap D T):=by
    apply IsLocalization.injective_of_map_algebraMap_zero (M:=p.primeCompl) D (algebraMap D T)
    intro x hx
    rw [←IsScalarTower.algebraMap_apply B D T, IsScalarTower.algebraMap_apply B A T] at hx
    have h := (IsLocalization.injective T dn).comp inj
    have ex:x=0 := h ((show algebraMap A T (algebraMap B A x)=0 from hx).trans (by simp))
    simp [ex]
  letI : Module.IsTorsionFree D T:=Module.isTorsionFree_iff_algebraMap_injective.mpr db
  letI : Algebra.IsEtaleAt D q:=Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  letI : Algebra.FormallyEtale B D:=Algebra.FormallyEtale.of_isLocalization p.primeCompl
  letI : Algebra.FormallyEtale B (Localization.AtPrime q):= .comp B D _
  letI : Algebra.IsEtaleAt B Q := (Algebra.FormallyEtale.iff_of_equiv e).mpr inferInstance
  exact Algebra.exists_etale_of_isEtaleAt Q

end EAC.ResultI.Weighted15
end
