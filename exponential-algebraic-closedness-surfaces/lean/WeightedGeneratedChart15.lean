module
public import WeightedSurfaceDimension15
@[expose] public section
noncomputable section
open Set HahnSeries Algebra
namespace EAC.ResultI.Weighted15
variable {K L F:Type} [Field K] [Field L] [Field F] [Algebra K F] [Algebra K L]
variable {J:Type} [Finite J]

abbrev ScaledChart (K:Type) [Field K] {F:Type} [Field F] [Algebra K F] {J:Type} (x:J→F) :=
  Algebra.adjoin K (Set.range x)
def chartGen (x:J→F) (j:J) : ScaledChart K x := ⟨x j,Algebra.subset_adjoin ⟨j,rfl⟩⟩

instance chart_finiteType (x:J→F) : Algebra.FiniteType K (ScaledChart K x) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem chart_regular (x:J→F) (φ:F→ₐ[K]HahnSeries ℤ L) (reg:∀j,0≤(φ (x j)).orderTop)
    (a:ScaledChart K x) : 0≤(φ a.val).orderTop := by
  refine Algebra.adjoin_induction (p:=fun r _=>0≤(φ r).orderTop) ?_ ?_ ?_ ?_ a.property
  · rintro _ ⟨j,rfl⟩; exact reg j
  · intro c
    rw [φ.commutes,HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C,HahnSeries.C_apply]
    exact orderTop_single_le
  · intro b c _ _ hb hc
    rw [map_add]
    exact (le_min hb hc).trans min_orderTop_le_orderTop_add
  · intro b c _ _ hb hc
    rw [map_mul,orderTop_mul];exact add_nonneg hb hc

def NormalizedDivisorData {R:Type} [CommRing R] [IsDomain R] [Algebra K R]
    (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ) (reg:∀x,0≤(φ x).orderTop) (t:R) : Prop :=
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
          (f x).orderTop=((m:ℤ):WithTop ℤ)

theorem generated_surface_divisor [Algebra ℂ L] {n d:ℕ} (Y:Set (Vec n)) (prime:ClosedPrime Y)
    (upper:¬AtLeast Y id (d+1)) :
    letI : (Return14.coordIdeal Y).IsPrime:=Return14.coordPrime Y prime
    ∀(x:J→FractionRing (Polynomial (Return14.CoordRing Y))) (φ:FractionRing (Polynomial (Return14.CoordRing Y))→ₐ[ℂ]HahnSeries ℤ L) (reg:∀j,0≤(φ (x j)).orderTop)
      (time:J) (_: (φ (x time)).orderTop=1) (z:Fin d→J)
      (_: AlgebraicIndependent ℂ (fun i=>(φ (x (z i))).coeff 0)),
      NormalizedDivisorData (φ.comp (ScaledChart ℂ x).val) (φ.injective.comp Subtype.val_injective)
        (chart_regular x φ reg) (chartGen (K:=ℂ) x time) := by
  letI : (Return14.coordIdeal Y).IsPrime:=Return14.coordPrime Y prime
  intro x φ reg time ord z ind
  exact affine_branch_divisor (R:=ScaledChart ℂ x) (φ.comp (ScaledChart ℂ x).val) (φ.injective.comp Subtype.val_injective) (chart_regular x φ reg)
    (chartGen (K:=ℂ) x time) ord (fun i=>chartGen (K:=ℂ) x (z i)) ind
    (scaled_chart_bound Y prime upper (ScaledChart ℂ x).val Subtype.val_injective)

end EAC.ResultI.Weighted15
end
