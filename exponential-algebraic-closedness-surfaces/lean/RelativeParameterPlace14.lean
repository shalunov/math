module
public import RelativeFinitePlace14

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra ℂ R]
    [Algebra R[X] K] [Algebra ℂ K] [IsScalarTower ℂ R[X] K]
    [FaithfulSMul R[X] K] {ι : Type} [Fintype ι]

/-- A polynomial-parameter fiber can be specialized above every complex point
    on one principal base open, with the parameter still transcendental.
    This is a genuine one-dimensional residue function field, not a closed
    point masquerading as a curve. -/
theorem parameter_curve_place (z : ι → K) (alg : ∀ i, IsAlgebraic R[X] (z i)) :
    ∃ d : R, d ≠ 0 ∧ ∀ (σ : R →ₐ[ℂ] ℂ), σ d ≠ 0 →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L)
        (φ : Algebra.adjoin R[X] (range z) →ₐ[ℂ] L),
        Algebra.trdeg ℂ L = 1 ∧
        (∀ a : R, φ (algebraMap R[X] _ (C a)) = algebraMap ℂ L (σ a)) ∧
        Transcendental ℂ (φ (algebraMap R[X] _ X)) := by
  classical
  let S := Algebra.adjoin R[X] (range z)
  let T := FractionRing ℂ[X]
  let j := IsScalarTower.toAlgHom ℂ ℂ[X] T
  have hj : Function.Injective j := IsFractionRing.injective ℂ[X] T
  let _ : Algebra.IsAlgebraic ℂ[X] T := IsLocalization.isAlgebraic _ (nonZeroDivisors ℂ[X])
  have dim : Algebra.trdeg ℂ T = 1 := by
    have ht := (IsTranscendenceBasis.polynomial Unit ℂ).algebraMap_comp (A := T)
    simpa using ht.cardinalMk_eq_trdeg.symm
  obtain ⟨g,hg,special⟩ := finite_curve_spread z alg
  refine ⟨g.leadingCoeff,leadingCoeff_ne_zero.mpr hg,fun σ hs => ?_⟩
  let τ := j.comp (Polynomial.mapAlgHom σ)
  have hτ : τ g ≠ 0 := by
    intro h
    have h' : g.map σ.toRingHom = 0 := hj (h.trans (map_zero j).symm)
    apply hs
    have c := congrArg (fun p : ℂ[X] => p.coeff g.natDegree) h'
    simp only [coeff_map,coeff_natDegree,coeff_zero] at c
    exact c
  obtain ⟨L,_,_,φ,bd,ker⟩ := special T τ hτ
  let ρ := φ.comp (IsScalarTower.toAlgHom ℂ R[X] S)
  have trans : Transcendental ℂ (ρ X) := by
    apply transcendental_iff.mpr
    intro p hz
    rw [aeval_algHom_apply,aeval_X_left_eq_map] at hz
    have killed := (ker (p.map (algebraMap ℂ R))).mp hz
    have hp : (p.map (algebraMap ℂ R)).map σ.toRingHom = 0 := hj (killed.trans (map_zero j).symm)
    rw [map_map,show σ.toRingHom.comp (algebraMap ℂ R) = RingHom.id ℂ from RingHom.ext σ.commutes,map_id] at hp
    exact hp
  have e : Algebra.trdeg ℂ L = 1 := by
    apply le_antisymm (bd.trans dim.le)
    have h := (algebraicIndependent_unique_type_iff.mpr trans : AlgebraicIndependent ℂ (fun _ : Fin 1 => ρ X))
    simpa using h.cardinalMk_le_trdeg
  refine ⟨L,inferInstance,inferInstance,φ,e,fun a => ?_,trans⟩
  have hz : τ (C a - algebraMap ℂ R[X] (σ a)) = 0 := by
    change j ((C a - algebraMap ℂ R[X] (σ a)).map σ.toRingHom) = 0
    simp [Polynomial.algebraMap_apply,σ.commutes]
  have h := (ker _).mpr hz
  change ρ (C a - algebraMap ℂ R[X] (σ a)) = 0 at h
  rw [map_sub,ρ.commutes,sub_eq_zero] at h
  exact h

end EAC.ResultI.Count.HP.Path.Relative
end
