import Comparisons
import OmegaRectangle

/-!
Invariants and Universality, Corollary 16.4.3 (uni:answers).
Source: Boundary-of-Universality.tex, lines 3661–3695, at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

The comparison is between existence statements. The two counterexamples
use infinite cardinals as stipulated at the start of the chapter. For
the proof's additional uncountable example see lmsw_uncountable. The
GCH and Hechler cases of (b) are separated in ExtensionCases.
-/

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal Order InvariantsUniversality.MissingColors
open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18
open scoped Cardinal

/-- Fixed and moving outputs. Part (a) also excludes every list of length
at most κ at the smaller radius. In (b), RectangleSize gives the indexed
number and the ordinary binary-table minimum. Part (c) uses a common
input map throughout, equivalent to separate maps by common_iff_separate. -/
theorem fixed_and_moving_outputs :
    (∀ k : Cardinal.{u}, k.IsSingular →
      succ k.ord.cof < k ∧ RadiusObstruction k ∧ ¬ Sierpinski (Label k) ∧
      ∀ (J : Type u) (D : J → Label k × Label k → Label k),
        ListCovers (Label (succ k.ord.cof)) (Label (succ k.ord.cof)) D → k < #J) ∧
    (Komega.{u}.IsStrongLimit →
      (EndTableUniversal Komega.{u} ℵ₁ ↔ ℵ₁ < Cardinal.lift.{u} printedBoundingNumber) ∧
      (ℵ₁ < Cardinal.lift.{u} printedBoundingNumber → RectangleSize Komega.{u} 1) ∧
      (Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ →
        RectangleSize Komega.{u} (2 ^ Komega.{u}))) ∧
    ((¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → CommonSierpinski (Label k) → ModelUniversal (Label k)) ∧
      (¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → ModelUniversal (Label k) → CommonSierpinski (Label k)) ∧
      (∀ k : Cardinal.{u}, ℵ₀ ≤ k → k ^ ℵ₀ = k →
        CommonSierpinski (Label k) → ModelUniversal (Label k))) := by
  obtain ⟨notMS, notSM, shift⟩ := comparisons.{u}
  refine ⟨?_, omega_rectangle, notSM, notMS, fun k hk he h =>
    shift k hk he (separate_of_common h)⟩
  intro k hk
  obtain ⟨small, radius, no⟩ := singular_square hk
  exact ⟨small, radius, no, radius_list_lower hk⟩

end InvariantsUniversality.FixedMoving
