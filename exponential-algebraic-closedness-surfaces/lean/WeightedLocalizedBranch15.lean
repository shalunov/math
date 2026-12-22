module
public import WeightedValuativeCenter15
public import WeightedNormalizationLift15
public import WeightedNormalizedOrder15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L R:Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R] [Algebra K R]

/-- At the actual residue center every denominator has *zero*, not just
nonnegative, order. Hence the Laurent embedding extends across the local
ring and the same physical branch dominates it. -/
theorem localize_branch (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) :
    let P:=RingHom.ker (branchResidue φ reg).toRingHom
    letI : P.IsPrime := RingHom.ker_isPrime _
    ∃ f:Localization.AtPrime P →+* HahnSeries ℤ L,
      Function.Injective f ∧ (∀a:R,f (algebraMap _ _ a)=φ a) ∧
      ∀x,0≤(f x).orderTop := by
  classical
  let P:=RingHom.ker (branchResidue φ reg).toRingHom
  haveI : P.IsPrime:=RingHom.ker_isPrime _
  let S:=Localization.AtPrime P
  have den (b:P.primeCompl) : (φ (b:R)).orderTop=0 := by
    apply le_antisymm _ (reg _)
    have n : (φ (b:R)).coeff 0≠0 := fun h =>b.property h
    exact orderTop_le_of_coeff_ne_zero n
  have un (b:P.primeCompl) : IsUnit (φ.toRingHom b) := by
    apply isUnit_iff_ne_zero.mpr
    intro z
    have o:=den b
    change φ (b:R)=0 at z
    simp [z] at o
  let f:S→+*HahnSeries ℤ L := IsLocalization.lift un
  have eq (a:R):f (algebraMap R S a)=φ a := IsLocalization.lift_eq un _
  refine ⟨f,?_,eq,?_⟩
  · apply (IsLocalization.lift_injective_iff un).mpr
    intro x y
    exact (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors).eq_iff.trans inj.eq_iff.symm
  · intro x
    obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj P.primeCompl x
    have h:=congrArg (fun y:S => (f y).orderTop) e
    change (f (x * algebraMap R S (b:R))).orderTop=(f (algebraMap R S a)).orderTop at h
    rw [map_mul,eq,eq,orderTop_mul,den,add_zero] at h
    exact h ▸ reg a

end EAC.ResultI.Weighted15
end
