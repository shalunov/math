import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The reduced power by the cofinite filter
R-linear variant of the sequence construction in JointGroupsSequenceExact.
-/

namespace PIDVariant
universe u v
noncomputable section
variable (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

def eventuallyZero : Submodule R (ℕ → A) where
  carrier := {f | ∃ N : ℕ, ∀ n ≥ N, f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N,hN⟩ ⟨M,hM⟩
    exact ⟨max N M, fun n hn => by
      change f n + g n = 0
      rw [hN n ((le_max_left N M).trans hn), hM n ((le_max_right N M).trans hn), add_zero]⟩
  smul_mem' := by
    rintro d f ⟨N,hN⟩
    exact ⟨N, fun n hn => by change d • f n = 0; rw [hN n hn, smul_zero]⟩

abbrev Reduced := (ℕ → A) ⧸ eventuallyZero R A

def sequenceMk : (ℕ → A) →ₗ[R] Reduced R A := (eventuallyZero R A).mkQ

variable {A}

theorem sequenceMk_surjective : Function.Surjective (sequenceMk R (A := A)) :=
  (eventuallyZero R A).mkQ_surjective

theorem sequenceMk_eq_iff (f g : ℕ → A) :
    sequenceMk R A f = sequenceMk R A g ↔ ∃ N : ℕ, ∀ n ≥ N, f n = g n := by
  rw [← sub_eq_zero, ← map_sub]
  change Submodule.Quotient.mk (f - g) = (0 : Reduced R A) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ N : ℕ, ∀ n ≥ N, f n - g n = 0) ↔ _
  simp only [sub_eq_zero]

variable (A)

def sequenceDiagonal : A →ₗ[R] Reduced R A :=
  (sequenceMk R A).comp (LinearMap.const : A →ₗ[R] ℕ → A)

theorem sequenceDiagonal_injective : Function.Injective (sequenceDiagonal R A) := by
  intro x y h
  obtain ⟨N,hN⟩ := (sequenceMk_eq_iff R (fun _ => x) (fun _ => y)).mp h
  exact hN N le_rfl

#print axioms sequenceMk_eq_iff
#print axioms sequenceDiagonal_injective

end
end PIDVariant
