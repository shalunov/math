module
public import WeightedLocalizedBranch15
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.Submodule
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L R:Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R] [Algebra K R]

theorem normalized_local_isDVR [IsNoetherianRing R] [IsIntegrallyClosed R]
    (P:Ideal R) [P.IsPrime] (h:P.height=1) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  let S:=Localization.AtPrime P
  have dim : ringKrullDim S=1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S,h];rfl
  have nf : ¬IsField S := fun e=>zero_ne_one ((ringKrullDim_eq_zero_of_isField e).symm.trans dim)
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI closed : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S P.primeCompl P.primeCompl_le_nonZeroDivisors
  haveI dim1 : Ring.DimensionLEOne S := ⟨fun {p} hp=>Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    (Ring.krullDimLE_iff.mpr (by simp [dim])) p hp⟩
  haveI ded : IsDedekindRing S := { closed with }
  exact ((IsDiscreteValuationRing.TFAE S nf).out 1 3).mpr (inferInstance : IsDedekindDomain S)

/-- Normalize and localize at the literal prime cut out by the branch;
the physical t itself simply cuts this one divisor. -/
theorem actual_DVR [IsNoetherianRing R] [IsIntegrallyClosed R]
    {d:ℕ} (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ) (reg:∀x,0≤(φ x).orderTop)
    (t:R) (ord:(φ t).orderTop=1) (z:Fin d→R)
    (ind:AlgebraicIndependent K (fun i=>(φ (z i)).coeff 0))
    (bound:∀m (v:Fin m→R),AlgebraicIndependent K v→m≤d+1) :
    let P:=RingHom.ker (branchResidue φ reg).toRingHom
    letI : P.IsPrime:=RingHom.ker_isPrime _
    P ∈ (Ideal.span {t}).minimalPrimes ∧
    ∃ _h:IsDiscreteValuationRing (Localization.AtPrime P),
       Irreducible (algebraMap R (Localization.AtPrime P) t) ∧
       ∃ f:Localization.AtPrime P →+* HahnSeries ℤ L,
       Function.Injective f ∧ (∀a:R,f (algebraMap _ _ a)=φ a) ∧
       ∀x,x≠0 → ∃m:ℕ,IsDiscreteValuationRing.addVal (Localization.AtPrime P) x=m ∧
          (f x).orderTop=((m:ℤ):WithTop ℤ) := by
  classical
  let P:=RingHom.ker (branchResidue φ reg).toRingHom
  haveI : P.IsPrime:=RingHom.ker_isPrime _
  obtain ⟨component,h⟩:=actual_branch_center φ reg t ord z ind bound
  letI dvd:=normalized_local_isDVR P h
  obtain ⟨f,fi,eq,hr⟩:=localize_branch φ inj reg
  have ot : (f (algebraMap R (Localization.AtPrime P) t)).orderTop=1 := (eq t) ▸ ord
  obtain ⟨prime,all⟩:=normalized_parameter f fi hr _ ot
  exact ⟨component,dvd,prime,f,fi,eq,all⟩

end EAC.ResultI.Weighted15
end
