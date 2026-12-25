import PID.Program
import PID.FractionCogenerator

/-! The common module and the free cyclic type. -/
open scoped Cardinal nonZeroDivisors
namespace PIDVariant
noncomputable section
universe u
variable (R : Type u) [CommRing R] [IsDomain R]

/-- R/(0) is the free cyclic type and belongs in the K component. -/
theorem zero_residue :
    (∃ f : Cyc (0 : R) →ₗ[R] FractionRing R, Function.Injective f) ∧
    ¬ ∃ f : Cyc (0 : R) →ₗ[R] FracQuot R, Function.Injective f := by
  let e : Cyc (0 : R) ≃ₗ[R] R := Submodule.quotEquivOfEqBot _ (by simp)
  refine ⟨⟨(Algebra.linearMap R (FractionRing R)).comp e.toLinearMap,
    (IsFractionRing.injective R (FractionRing R)).comp e.injective⟩, ?_⟩
  rintro ⟨f,hf⟩
  let g := f.comp e.symm.toLinearMap
  obtain ⟨a,ha⟩ := fracQuot_torsion R (x := g 1)
  have hz : g (a : R) = g 0 := by
    rw [map_zero, ← mul_one (a : R), ← smul_eq_mul, map_smul]
    exact ha
  exact nonZeroDivisors.coe_ne_zero a (hf.comp e.symm.injective hz)

variable [Countable R] [IsPrincipalIdealRing R]

/-- The uniform H of the common-module lemma, without arithmetic assumptions. -/
theorem common_module {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    #(Bank R b.out) ≤ b ∧ #(Big R b.out) ≤ b ^ ℵ₀ ∧
    (∀ (A : Type u) [AddCommGroup A] [Module R A], #A ≤ b →
      ∃ e : A →ₗ[R] Big R b.out, PureLinearEmbedding e) ∧
    PureInjectiveIn.{u,u,u} R (Big R b.out) ∧
    ∃ r : Reduced R (Big R b.out) →ₗ[R] Big R b.out,
      ∀ x, r (sequenceDiagonal R (Big R b.out) x) = x := by
  have hl : #(Bank R b.out) ≤ b := bank_size hb (Cardinal.mk_out b).le
  refine ⟨hl, reduced_card R hl, ?_, reduced_pure_injective R (Bank R b.out),
    reduced_diagonal_retract R (Bank R b.out)⟩
  intro A _ _ ha
  let T := (cyclic_stages R A).some
  obtain ⟨e⟩ := (Cardinal.le_def _ b.out).mp
    ((letter_size (R := R) hb ha).trans_eq (Cardinal.mk_out b).symm)
  exact ⟨T.embed e,T.embed_pure e⟩

#print axioms zero_residue
#print axioms common_module
end
end PIDVariant
