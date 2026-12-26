import RegressiveOperations
import MissingColorsExact
import Mathlib.SetTheory.Cardinal.Continuum

universe u

namespace InvariantsUniversality.FixedMoving

/-- One square table with two independent relabelings for each target. -/
def Sierpinski (K : Type u) : Prop :=
  ∃ F : K → K → K, ∀ A : K → K → K,
    ∃ a b : K → K, ∀ x y, F (a x) (b y) = A x y

/-- A single embedding has to respect both inputs and the output.
Use the book project's binary-algebra predicate (the adjacent remark). -/
def ModelUniversal (K : Type u) : Prop :=
  ∃ F : K → K → K, InvariantsUniversality.Boundary.RegressiveOperations.Universal F

open Cardinal InvariantsUniversality.MissingColors

/-- The common-input formulation of LMSW Definition 7.3. -/
def CommonSierpinski (K : Type u) : Prop :=
  ∃ F : K → K → K, ∀ A : K → K → K, ∃ h : K → K, ∀ x y, F (h x) (h y) = A x y

theorem separate_of_common {K : Type u} (h : CommonSierpinski K) : Sierpinski K := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun A => ?_⟩
  obtain ⟨a, ha⟩ := hF A
  exact ⟨a, a, ha⟩

/-- The existential statements coincide for infinite carriers. The
common-input host may differ from the original two-input host. -/
theorem common_iff_separate {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) :
    CommonSierpinski (Label k) ↔ Sierpinski (Label k) := by
  refine ⟨separate_of_common, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨p⟩ : Nonempty ((Label k × Label k) ≃ Label k) :=
    Cardinal.eq.mp (by rw [mk_prod, Cardinal.lift_id, label_card, mul_eq_self hk])
  refine ⟨fun x y => F (p.symm x).1 (p.symm y).2, fun A => ?_⟩
  obtain ⟨a,b,hab⟩ := hF A
  exact ⟨fun x => p (a x, b x), fun x y => by simp only [p.symm_apply_apply, hab]⟩

end InvariantsUniversality.FixedMoving
