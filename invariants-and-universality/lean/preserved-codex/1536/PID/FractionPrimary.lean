module
public import PID.FractionCogenerator
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent

/-! The individual primary factors in the injective hull description. -/
@[expose] public section
namespace PIDVariant
open IsDedekindDomain Submodule.IsPrincipal
open scoped Classical nonZeroDivisors
noncomputable section
universe u

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- Every nonzero cyclic submodule meets the image nontrivially. -/
def EssentialImage (f : M →ₗ[R] N) : Prop :=
  ∀ y : N, y ≠ 0 → ∃ a : R, a • y ≠ 0 ∧ ∃ x, f x = a • y

/-- An injective hull is an injective module containing the original module
as an essential submodule. -/
def IsHull (f : M →ₗ[R] N) : Prop :=
  Module.Injective R N ∧ Function.Injective f ∧ EssentialImage f

variable [IsDomain R] [IsPrincipalIdealRing R]

abbrev Primary (p : HeightOneSpectrum R) := Ideal.primaryComponent (FracQuot R) p.asIdeal

theorem primary_divisible (p : HeightOneSpectrum R) {a : R} (ha : a ≠ 0) (x : Primary p) :
    ∃ y : Primary p, a • y = x := by
  let u : FracQuot R →ₗ[R] FracQuot R := a • LinearMap.id
  have hu : Function.Surjective u := fracQuot_divisible R ha
  obtain ⟨y, hy⟩ := Ideal.primaryComponent.map_surjective (fracQuot_torsion R) p u hu x
  exact ⟨y, Subtype.ext (congrArg Subtype.val hy)⟩

omit [IsDomain R] in
theorem primary_mem (p : HeightOneSpectrum R) (x : FracQuot R) :
    x ∈ Primary p ↔ ∃ n : ℕ, (generator p.asIdeal) ^ n • x = 0 := by
  rw [Primary, Ideal.primaryComponent_mem]
  apply exists_congr
  intro n
  rw [← Submodule.mem_torsionBy_iff, ← Submodule.torsionBySet_ideal_span_singleton_eq,
    ← Ideal.span_singleton_pow, Ideal.span_singleton_generator]

omit [IsPrincipalIdealRing R] in
theorem first_layer {a : R} (ha : a ≠ 0) (x : FracQuot R) (hx : a • x = 0) :
    ∃ t : R, (integralCopy R).mkQ
      (algebraMap R (FractionRing R) t / algebraMap R (FractionRing R) a) = x := by
  obtain ⟨z, rfl⟩ := (integralCopy R).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨t, ht⟩ := hx
  change algebraMap R (FractionRing R) t = a • z at ht
  rw [Algebra.smul_def] at ht
  refine ⟨t, congrArg (integralCopy R).mkQ ?_⟩
  have ha' : algebraMap R (FractionRing R) a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp ha
  rw [div_eq_iff ha', ht, mul_comm]

theorem primary_simple_hull (p : HeightOneSpectrum R) :
    ∃ e : (R ⧸ p.asIdeal) →ₗ[R] Primary p, IsHull e := by
  let a := generator p.asIdeal
  have ha : a ≠ 0 := mt (eq_bot_iff_generator_eq_zero p.asIdeal).mpr p.ne_bot
  have h := exists_residue_embedding R a ha
  change ∃ g : (R ⧸ Ideal.span {generator p.asIdeal}) →ₗ[R] FracQuot R, _ at h
  rw [Ideal.span_singleton_generator] at h
  obtain ⟨g, hg, hform⟩ := h
  have hmem (x : R ⧸ p.asIdeal) : g x ∈ Primary p := by
    obtain ⟨t, rfl⟩ := p.asIdeal.mkQ_surjective x
    apply (primary_mem p _).mpr
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_smul, ← map_smul, smul_eq_mul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero p.asIdeal).mpr
        (p.asIdeal.mul_mem_right t (generator_mem p.asIdeal)), map_zero]
  let e := g.codRestrict (Primary p) hmem
  refine ⟨e, (baer_of_divisible R (primary_divisible p)).injective,
    fun _ _ he => hg (congrArg Subtype.val he), ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := (primary_mem p _).mp y.property
  have exists_layer (m : ℕ) (hm : a ^ m • (y : FracQuot R) = 0) :
      ∃ b : R, b • y ≠ 0 ∧ a • b • (y : FracQuot R) = 0 := by
    induction m with
    | zero => exact (hy (Subtype.ext (by simpa using hm))).elim
    | succ m ih =>
      by_cases hz : a ^ m • y = 0
      · exact ih (congrArg Subtype.val hz)
      · exact ⟨_, hz, by rwa [← mul_smul, ← pow_succ']⟩
  obtain ⟨b, hb, hk⟩ := exists_layer n hn
  obtain ⟨t, ht⟩ := first_layer ha _ hk
  exact ⟨b, hb, p.asIdeal.mkQ t, Subtype.ext ((hform t).trans ht)⟩

theorem simple_hull [IsSimpleModule R M] (hT : Module.IsTorsion R M) :
    ∃ (p : HeightOneSpectrum R) (e : M →ₗ[R] Primary p), IsHull e := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let p : HeightOneSpectrum R :=
    ⟨Ideal.torsionOf R M x, (IsSimpleModule.ker_toSpanSingleton_isMaximal R hx).isPrime,
      annihilator_ne_bot R M hT x⟩
  let d : (R ⧸ p.asIdeal) ≃ₗ[R] M := (LinearMap.toSpanSingleton R M x).quotKerEquivOfSurjective
    (IsSimpleModule.toSpanSingleton_surjective R hx)
  obtain ⟨e, hi, he, hs⟩ := primary_simple_hull p
  refine ⟨p, e ∘ₗ d.symm.toLinearMap, hi, he.comp d.symm.injective, fun y hy => ?_⟩
  obtain ⟨a,ha,z,hz⟩ := hs y hy
  exact ⟨a,ha,d z, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, hz]⟩

#print axioms primary_simple_hull
#print axioms simple_hull
end
end PIDVariant
