module

public import Minkowski50.SoninC
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

abbrev tauW (m : ℕ) := (turn (m+1):ℝ)
def wP (m : ℕ) (x : ℝ) := wV m x + bendW (tauW m) x*wY m x
def sonin (m : ℕ) (x : ℝ) :=
  ampW (tauW m) x * wY m x ^ 2 + wP m x ^ 2 / (ampW (tauW m) x * speedW (tauW m) x)

lemma wP_deriv (hx : 0 < x) (ha : tauW m < x^2) :
    HasDerivAt (wP m) (bendW (tauW m) x*wP m x -
      ampW (tauW m) x^2 * speedW (tauW m) x * wY m x) x := by
  obtain ⟨hy,hv⟩ := w_deriv m hx.ne'
  convert! hv.add ((bendW_deriv hx ha).mul hy) using 1
  rw [ampW_sq hx ha,wP]
  unfold tauW
  ring

def gainW (m : ℕ) (x : ℝ) :=
  slowW (tauW m) x * wP m x^2 / (ampW (tauW m) x * speedW (tauW m) x^2)

lemma sonin_deriv (hx : 0 < x) (ha : tauW m < x^2) :
    HasDerivAt (sonin m) (gainW m x) x := by
  have hc := ampW_pos hx ha
  have hb := speedW_pos (Nat.cast_nonneg _) ha
  have hi := (w_deriv m hx.ne').1
  convert! ((ampW_deriv hx ha).mul (hi.pow 2)).add
    (((wP_deriv hx ha).pow 2).div ((ampW_deriv hx ha).mul (speedW_deriv ha))
      (mul_pos hc hb).ne') using 1
  simp only [gainW,Pi.pow_apply,Pi.mul_apply]
  field_simp
  rw [wP]
  ring

lemma sonin_mono (m : ℕ) : MonotoneOn (sonin m) (Ioi (√(tauW m))) := by
  have hh : ∀ x ∈ Ioi (√(tauW m)), 0 < x ∧ tauW m < x^2 := by
    intro x hx
    have ht : √(tauW m) < x := hx
    have h := (sqrt_nonneg _).trans_lt ht
    exact ⟨h,(Real.sqrt_lt (Nat.cast_nonneg _) h.le).mp ht⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (sonin_deriv (hh x hx).1 (hh x hx).2).continuousAt.continuousWithinAt)
    (f':=gainW m) ?_ ?_
  · intro x hx
    exact (sonin_deriv (hh x (interior_subset hx)).1
      (hh x (interior_subset hx)).2).hasDerivWithinAt
  · intro x hx
    obtain ⟨hg,hi⟩ := hh x (interior_subset hx)
    exact div_nonneg (mul_nonneg (slowW_nn hg (Nat.cast_nonneg _) hi) (sq_nonneg _))
      (mul_nonneg (ampW_pos hg hi).le (sq_nonneg _))

end Inhomogeneous
end
