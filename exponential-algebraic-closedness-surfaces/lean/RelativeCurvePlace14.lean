module
public import RelativeFastRow14

@[expose] public section
noncomputable section
open Set Cardinal
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {R S K T : Type} [CommRing R] [CommRing S] [Field T] [Algebra ℂ R]
    [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] [Algebra ℂ T]

/-- A field-valued specialization of the base lifts through an integral
    extension into a residue field of no larger transcendence degree. Unlike
    the complex-point lifting lemma, the image of the base need not be ℂ
    or even a field. All base equations are reflected, not only preserved. -/
theorem integral_curve_lift [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (σ : R →ₐ[ℂ] T) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (φ : S →ₐ[ℂ] L),
      Algebra.trdeg ℂ L ≤ Algebra.trdeg ℂ T ∧
      ∀ a : R, φ (algebraMap R S a) = 0 ↔ σ a = 0 := by
  let I := RingHom.ker σ.toRingHom
  have hp : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q,hQ⟩ := (Ideal.nonempty_primesOver (S := S) I).some
  obtain ⟨hpQ,over⟩ := hQ
  let L := FractionRing (S ⧸ Q)
  let π := Ideal.Quotient.mkₐ ℂ Q
  let j := IsScalarTower.toAlgHom ℂ (S ⧸ Q) L
  let φ := j.comp π
  have bound1 : Algebra.trdeg ℂ (R ⧸ I) ≤ Algebra.trdeg ℂ T :=
    trdeg_le_of_injective (Ideal.kerLiftAlg σ) (Ideal.kerLiftAlg_injective σ)
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (R ⧸ I)
  have hb' := hb.algebraMap_comp (A := S ⧸ Q)
  let _ : Algebra.IsAlgebraic (S ⧸ Q) L := IsLocalization.isAlgebraic _ (nonZeroDivisors (S ⧸ Q))
  have hb'' := hb'.algebraMap_comp (A := L)
  refine ⟨L,inferInstance,inferInstance,φ,?_,fun a => ?_⟩
  · rw [← hb''.cardinalMk_eq_trdeg,hb.cardinalMk_eq_trdeg]
    exact bound1
  · change j (π (algebraMap R S a)) = 0 ↔ _
    have hj : Function.Injective j := IsFractionRing.injective (S ⧸ Q) L
    rw [← map_zero j,hj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_of_liesOver Q I a).symm

end EAC.ResultI.Count.HP.Path.Relative
end
