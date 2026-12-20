module

public import SKOscillatorContact
public import SKOriginalWick
public import SKMarkedLaw
public import SKOriginalExactCircleMatching

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro WardSpectral
open scoped Topology

namespace SK
open PhysicalRenewal.Mehl

/-- Literal one-mode coefficient in the original Fock convention
`H_b − ΓX + Z g (b+b†)`. -/
def r102ProbeCoupling (β u w : ℝ) : ℝ :=
  Real.sqrt ((2*u/β^2) * ((1-Real.exp (-w*β))/(1+Real.exp (-w*β))))

theorem r102_physical_probe_coupling_pos {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) : 0<r102ProbeCoupling β u w := by
  apply Real.sqrt_pos.2
  exact mul_pos (div_pos (by positivity) (by positivity))
    (div_pos (SKFock.foldedOsc_denom_pos hw hb) (by positivity))

def r102ProbeBath (β u w t : ℝ) : ℝ :=
  originalFoldedBath (fun _ : Unit => w) (fun _ => r102ProbeCoupling β u w) β t

/-- The positive oscillator's actual physical half-action changes to the
stock thermal unit-clock test with the exact circle Jacobian. -/
theorem r102_physical_probe_fold_on_clock {β u w t : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (ht : t∈Icc (0:ℝ) β) :
    β^2/2 * r102ProbeBath β u w t = u * thermal β t w := by
  have hd := SKFock.foldedOsc_denom_pos hw hb
  have hs : 0 < 1+Real.exp (-w*β) := by positivity
  have hr : 0 ≤ (2*u/β^2) * ((1-Real.exp (-w*β))/(1+Real.exp (-w*β))) :=
    (mul_pos (div_pos (by positivity) (by positivity)) (div_pos hd hs)).le
  simp only [r102ProbeBath, originalFoldedBath, Fintype.sum_unique, r102ProbeCoupling,
    Real.sq_sqrt hr, SKFock.periodicOsc_agree w β t hb ht, SKFock.foldedOsc, thermal]
  rw [show -w*t = -t*w by ring, show -w*(β-t) = -(β-t)*w by ring,
    show -β*w = -w*β by ring]
  set E := Real.exp (-w*β)
  field_simp [hb.ne', hd.ne', hs.ne']

theorem r102_physical_probe_pair_point {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w)
    (y : ℝ×ℝ) (hy : |β*y.1-β*y.2|∈Icc (0:ℝ) β) :
    β^2/2 * r102ProbeBath β u w (β*y.1-β*y.2) = u*oscillator β w y := by
  have hr : ∀ x : ℝ, r102ProbeBath β u w x = r102ProbeBath β u w |x| := by
    intro x
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
    · simp only [r102ProbeBath, originalFoldedBath, Fintype.sum_unique, abs_of_neg h,
        (SKFock.periodicOsc_even w β hb) x]
  rw [hr, r102_physical_probe_fold_on_clock hb hu hw hy, oscillator, abs_of_pos hw]

theorem r102_physical_probe_mark_ae {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w) :
    (fun y : ℝ×ℝ => β^2/2 * r102ProbeBath β u w (β*y.1-β*y.2))
      =ᵐ[clock2] ((u • probeMark hb w) : Kern) := by
  filter_upwards [ae_clock, (osc_mem hb w).coeFn_toLp, Lp.coeFn_smul u (probeMark hb w)]
    with y hy hosc hsmul
  exact (r102_physical_probe_pair_point hb hu hw y
    (time_gap (clock_duration hb hy.1) (clock_duration hb hy.2))).trans
    (by simpa only [Pi.smul_apply, smul_eq_mul, probeMark, hosc] using hsmul.symm)

def r102PhysicalProbeAction {n : ℕ} (β u w : ℝ) (p : History n) : ℝ :=
  n * ∫ y, (β^2/2 * r102ProbeBath β u w (β*y.1-β*y.2)) * crossQ β p p y ∂clock2

theorem r102_actual_positive_probe_action {n : ℕ} {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (p : History n) :
    r102PhysicalProbeAction β u w p = localMark β (u • probeMark hb w) p := by
  rw [r102PhysicalProbeAction, localMark, test_repr]
  congr 1
  apply integral_congr_ae
  filter_upwards [r102_physical_probe_mark_ae hb hu hw] with y hy
  exact congrArg (· * crossQ β p p y) hy

theorem r102_actual_positive_probe_weight {n : ℕ} {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n) (p : History n) :
    pathWeight β 1 0 (u • probeMark hb w) g p =
      pathWeight β 1 0 0 g p * Real.exp (r102PhysicalProbeAction β u w p) := by
  rw [r102_actual_positive_probe_action hb hu hw p]
  simp only [pathWeight, markTerm, one_mul, zero_mul, add_zero, inner_zero_left, mul_zero,
    localMark, ← Real.exp_add]

/-- The stock positive probe is exactly the normalized original finite
Gibbs-path tilt by the literal calibrated physical oscillator action;
both numerator and partition function have the same tilt. -/
theorem r102_actual_normalized_positive_probe {n : ℕ} {Γ β u w : ℝ}
    (hΓ : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n)
    {A : Set (History n)} (hA : MeasurableSet A) :
    (tiltedPathLaw Γ β (u • probeMark hb w) g).real A =
      (∫ p in A, pathWeight β 1 0 0 g p * Real.exp (r102PhysicalProbeAction β u w p)
          ∂freeLoops n Γ β) /
      (∫ p, pathWeight β 1 0 0 g p * Real.exp (r102PhysicalProbeAction β u w p)
          ∂freeLoops n Γ β) := by
  rw [tilted_real hΓ hb _ g hA, volumeZ]
  simp_rw [r102_actual_positive_probe_weight hb hu hw]

#print axioms SK.r102_physical_probe_fold_on_clock
#print axioms SK.r102_actual_positive_probe_action
#print axioms SK.r102_actual_normalized_positive_probe

end SK
