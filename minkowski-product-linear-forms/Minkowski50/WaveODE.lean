module

public import Minkowski50.WavePair
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

def wA (a x : ℝ) := 1-a/x^2

lemma turn_cast (m : ℕ) : (turn (m+1):ℝ) = ((m:ℝ)+1)*m := by
  simp [turn]

theorem w_deriv (m : ℕ) (hx : x ≠ 0) :
    HasDerivAt (wY m) (wV m x) x ∧
    HasDerivAt (wV m) (-wA (turn (m+1)) x*wY m x) x := by
  induction m with
  | zero =>
    simp only [show wY 0 = sin by funext q; exact wY_base q,
      show wV 0 = cos by funext q; exact wV_base q,turn_cast,wA]
    simpa using And.intro (Real.hasDerivAt_sin x) (Real.hasDerivAt_cos x)
  | succ m ih =>
    have hu := (hasDerivAt_const x ((m:ℝ)+1)).div (hasDerivAt_id' x) hx
    have ht : HasDerivAt (wY (m+1)) (wV (m+1) x) x := by
      have hr := (((hu.mul ih.1).sub ih.2).const_mul (2*(m:ℝ)+3)).congr_of_eventuallyEq
        (f₁:=wY (m+1)) (by
          filter_upwards [eventually_ne_nhds hx] with y hy
          exact wY_step _ hy)
      convert! hr using 1
      rw [wV_step m hx,wY_step m hx,turn_cast,wA,Pi.div_apply]
      field_simp
      ring
    refine ⟨ht,?_⟩
    have hr := ((ih.1.const_mul (2*(m:ℝ)+3)).sub (hu.mul ht)).congr_of_eventuallyEq
      (f₁:=wV (m+1)) (by
        filter_upwards [eventually_ne_nhds hx] with y hy
        exact wV_step _ hy)
    convert! hr using 1
    rw [wV_step m hx,wY_step m hx,turn_cast,wA,Pi.div_apply]
    push_cast
    field_simp
    ring

end Inhomogeneous
end
