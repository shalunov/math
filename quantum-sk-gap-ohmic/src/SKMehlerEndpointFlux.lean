module

public import SKMehlerMatsubara

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Finset

namespace SK.PhysicalRenewal.Mehl

/-- Value of an actual homogeneous oscillator mode propagated over one
ordinary interval, starting from value x and its first derivative p. -/
def oscillEndpoint (Ω x p d : ℝ) : ℝ :=
  Real.cosh (Ω*d)*x+(Real.sinh (Ω*d)/Ω)*p

def oscillEndpointPrime (Ω x p d : ℝ) : ℝ :=
  Ω*Real.sinh (Ω*d)*x+Real.cosh (Ω*d)*p

/-- The original Gaussian precision row at the left endpoint is minus the
true outgoing derivative; no step-size approximation or alternate force. -/
theorem periodic_precision_left_flux {Ω d : ℝ} (hΩ : 0<Ω) (hd : 0<d) (x p : ℝ) :
    (Ω/Real.sinh (Ω*d))*(Real.cosh (Ω*d)*x-oscillEndpoint Ω x p d) = -p := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ hd)
  unfold oscillEndpoint
  field_simp [hΩ.ne',hs.ne']
  ring

/-- The original Gaussian precision row at the right endpoint is the
derivative at the propagated endpoint, with exact hyperbolic curvature. -/
theorem periodic_precision_right_flux {Ω d : ℝ} (hΩ : 0<Ω) (hd : 0<d) (x p : ℝ) :
    (Ω/Real.sinh (Ω*d))*(Real.cosh (Ω*d)*oscillEndpoint Ω x p d-x) =
      oscillEndpointPrime Ω x p d := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ hd)
  unfold oscillEndpoint oscillEndpointPrime
  have h := Real.cosh_sq_sub_sinh_sq (Ω*d)
  have hh : Real.cosh (Ω*d)*(Real.cosh (Ω*d)*x+Real.sinh (Ω*d)/Ω*p)-x =
      (Real.sinh (Ω*d))^2*x+Real.cosh (Ω*d)*(Real.sinh (Ω*d)/Ω*p) := by
    calc
      _ = ((Real.cosh (Ω*d))^2-1)*x+
          Real.cosh (Ω*d)*(Real.sinh (Ω*d)/Ω*p) := by ring
      _ = _ := by rw [show (Real.cosh (Ω*d))^2-1=(Real.sinh (Ω*d))^2 by linarith]
  rw [hh]
  field_simp [hΩ.ne',hs.ne']

/-- The actual folded Mehler covariance is exactly propagated within a
seam-free arc, not merely a solution asymptotically near zero. -/
theorem loopGreen_flow {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) (x d : ℝ) :
    loopGreen Ω β (x+d) =
      oscillEndpoint Ω (loopGreen Ω β x) (loopGreenPrime Ω β x) d := by
  have hs := Real.sinh_pos_iff.mpr (show 0<Ω*β/2 by positivity)
  unfold loopGreen loopGreenPrime oscillEndpoint
  rw [show Ω*(x+d-β/2)=Ω*(x-β/2)+Ω*d by ring,Real.cosh_add]
  field_simp [hΩ.ne',hs.ne']

theorem loopGreenPrime_flow {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) (x d : ℝ) :
    loopGreenPrime Ω β (x+d) =
      oscillEndpointPrime Ω (loopGreen Ω β x) (loopGreenPrime Ω β x) d := by
  have hs := Real.sinh_pos_iff.mpr (show 0<Ω*β/2 by positivity)
  unfold loopGreen loopGreenPrime oscillEndpointPrime
  rw [show Ω*(x+d-β/2)=Ω*(x-β/2)+Ω*d by ring,Real.sinh_add]
  field_simp [hΩ.ne',hs.ne']
  ring

/-- Exact periodic covariance seam: incoming minus outgoing derivative is
one, which is the required identity column source of the cyclic precision. -/
theorem loopGreen_periodic_flux_jump {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) :
    loopGreenPrime Ω β β-loopGreenPrime Ω β 0=1 := by
  rw [loopGreenPrime_start hΩ hβ,loopGreenPrime_end hΩ hβ]
  norm_num

#print axioms periodic_precision_left_flux
#print axioms periodic_precision_right_flux
#print axioms loopGreen_flow
#print axioms loopGreen_periodic_flux_jump
end SK.PhysicalRenewal.Mehl
