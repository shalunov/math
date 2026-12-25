module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.SetTheory.Cardinal.Finsupp

/-! Fraction field and quotient for the countable PID variant of §15.3.6. -/

@[expose] public section

namespace PIDVariant
open Submodule.IsPrincipal
open scoped Cardinal
noncomputable section
universe u v

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The image of the integral domain in its field of fractions. -/
abbrev integralCopy : Submodule R (FractionRing R) :=
  LinearMap.range (Algebra.linearMap R (FractionRing R))

/-- The module K/R, using the actual field of fractions. -/
abbrev FracQuot := FractionRing R ⧸ integralCopy R

/-- The residue module embeds by sending the class of x to the class of x/a.
The nonzero condition is necessary, since K/R is a torsion module. -/
theorem exists_residue_embedding (a : R) (ha : a ≠ 0) :
    ∃ f : (R ⧸ Ideal.span {a}) →ₗ[R] FracQuot R, Function.Injective f ∧
      ∀ x : R, f (Submodule.Quotient.mk x) =
        (integralCopy R).mkQ (algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) a) := by
  let j := algebraMap R (FractionRing R)
  let f := (integralCopy R).mkQ ∘ₗ
    LinearMap.toSpanSingleton R (FractionRing R) (j a)⁻¹
  have hj : j a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp ha
  have hfx (x : R) : f x = (integralCopy R).mkQ (j x / j a) := by
    change (integralCopy R).mkQ (x • (j a)⁻¹) = _
    rw [Algebra.smul_def, div_eq_mul_inv]
  have hk : LinearMap.ker f = Ideal.span {a} := by
    ext x
    rw [LinearMap.mem_ker, hfx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, Ideal.mem_span_singleton]
    change (∃ b : R, j b = j x / j a) ↔ _
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, IsFractionRing.injective R (FractionRing R) ?_⟩
      change j x = j (a * b)
      rw [mul_comm, map_mul]
      exact ((eq_div_iff hj).mp hb).symm
    · rintro ⟨b, rfl⟩
      refine ⟨b, (eq_div_iff hj).mpr ?_⟩
      rw [mul_comm a, map_mul]
  suffices ∃ g : (R ⧸ LinearMap.ker f) →ₗ[R] FracQuot R, Function.Injective g ∧
      ∀ x : R, g (Submodule.Quotient.mk x) = (integralCopy R).mkQ (j x / j a) by
    rw [hk] at this
    exact this
  exact ⟨(LinearMap.range f).subtype ∘ₗ f.quotKerEquivRange.toLinearMap,
    Subtype.val_injective.comp f.quotKerEquivRange.injective, hfx⟩

theorem fraction_divisible {a : R} (ha : a ≠ 0) (x : FractionRing R) :
    ∃ y : FractionRing R, a • y = x := by
  have hj : algebraMap R (FractionRing R) a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp ha
  refine ⟨x / algebraMap R (FractionRing R) a, ?_⟩
  rw [Algebra.smul_def, mul_div_cancel₀ _ hj]

theorem fracQuot_divisible {a : R} (ha : a ≠ 0) (x : FracQuot R) :
    ∃ y : FracQuot R, a • y = x := by
  obtain ⟨z, rfl⟩ := (integralCopy R).mkQ_surjective x
  obtain ⟨w, rfl⟩ := fraction_divisible R ha z
  exact ⟨(integralCopy R).mkQ w, (map_smul _ _ _).symm⟩

omit [IsDomain R] in
theorem finsupp_divisible {Q : Type v} [AddCommGroup Q] [Module R Q]
    (h : ∀ {a : R}, a ≠ 0 → ∀ x : Q, ∃ y : Q, a • y = x)
    {ι : Type*} {a : R} (ha : a ≠ 0) (x : ι →₀ Q) :
    ∃ y : ι →₀ Q, a • y = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, smul_zero _⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨y, rfl⟩ := h₁
    obtain ⟨z, rfl⟩ := h₂
    exact ⟨y + z, smul_add _ _ _⟩
  | single i x =>
    obtain ⟨y, rfl⟩ := h ha x
    exact ⟨Finsupp.single i y, Finsupp.smul_single ..⟩

variable [IsPrincipalIdealRing R]

omit [IsDomain R] in
theorem baer_of_divisible {Q : Type v} [AddCommGroup Q] [Module R Q]
    (h : ∀ {a : R}, a ≠ 0 → ∀ x : Q, ∃ y : Q, a • y = x) :
    Module.Baer R Q := by
  intro I g
  by_cases hI : I = ⊥
  · subst I
    refine ⟨0, fun x hx => ?_⟩
    have hz : (⟨x, hx⟩ : (⊥ : Ideal R)) = 0 := Subtype.ext hx
    rw [hz, map_zero, LinearMap.zero_apply]
  let d : I := ⟨generator I, generator_mem I⟩
  obtain ⟨y, hy⟩ := h (mt (eq_bot_iff_generator_eq_zero I).mpr hI) (g d)
  refine ⟨LinearMap.toSpanSingleton R Q y, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := (mem_iff_eq_smul_generator I).mp hx
  have he : (⟨x, hx⟩ : I) = s • d := Subtype.ext hs
  rw [he, map_smul, ← hy, ← mul_smul]
  exact congrArg (fun z : R => z • y) hs

theorem fraction_injective : Module.Injective R (FractionRing R) :=
  (baer_of_divisible R (fraction_divisible R)).injective

theorem fracQuot_injective : Module.Injective R (FracQuot R) :=
  (baer_of_divisible R (fracQuot_divisible R)).injective

theorem fracQuot_copies_baer (α : Type v) : Module.Baer R (α →₀ FracQuot R) :=
  baer_of_divisible R (finsupp_divisible R (fracQuot_divisible R))

/-- Copies of K ⊕ K/R, with the two finite supports kept separately. -/
abbrev FreeHost (α : Type v) := (α →₀ FractionRing R) × (α →₀ FracQuot R)

theorem host_injective (α : Type v) : Module.Injective R (FreeHost R α) := by
  apply Module.Baer.injective
  apply baer_of_divisible
  intro a ha x
  obtain ⟨y, hy⟩ := finsupp_divisible R (fraction_divisible R) ha x.1
  obtain ⟨z, hz⟩ := finsupp_divisible R (fracQuot_divisible R) ha x.2
  exact ⟨(y, z), Prod.ext hy hz⟩

#print axioms exists_residue_embedding
#print axioms fraction_injective
#print axioms fracQuot_injective
#print axioms host_injective

end
end PIDVariant
