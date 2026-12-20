module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SK

/-- Nonconstant simultaneous-translation character of the unit circle. -/
def r102ClockCharacter (k : ℤ) (v : ℝ) : ℂ :=
  Complex.exp ((↑(-(2*Real.pi*(k:ℝ)*v)) : ℂ)*Complex.I)

theorem r102_clock_character_add (k : ℤ) (u v : ℝ) :
    r102ClockCharacter k (u+v)=r102ClockCharacter k u*r102ClockCharacter k v := by
  unfold r102ClockCharacter
  rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
  congr 2
  ring

/-- The two pin modulations yield exactly the source multiplier. -/
theorem r102_two_pin_character (k : ℤ) (u v : ℝ) :
    r102ClockCharacter k u+r102ClockCharacter k (u+v)=
      r102ClockCharacter k u*(1+r102ClockCharacter k v) := by
  rw [r102_clock_character_add,mul_add,mul_one]

private theorem r102_clock_character_zeros (k : ℤ) (hk : k≠0) :
    {v : ℝ | 1+r102ClockCharacter k v=0} ⊆
      range (fun j : ℤ=>(Real.pi+j*(2*Real.pi))/(-(2*Real.pi*(k:ℝ)))) := by
  intro v hv
  have hv' : r102ClockCharacter k v = -1 := by
    change (1:ℂ)+r102ClockCharacter k v=0 at hv
    linear_combination hv
  rw [r102ClockCharacter,←Complex.exp_pi_mul_I] at hv'
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hv'
  have jv := congrArg Complex.im hj
  simp [Complex.mul_im,Complex.mul_re] at jv
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd : -(2*Real.pi*(k:ℝ))≠0 := neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk')
  refine ⟨j,(eq_div_iff hd).mpr (?_) |>.symm⟩
  linarith only [jv]

theorem r102_clock_modulation_multiplier_ae_ne_zero (k : ℤ) (hk : k≠0)
    {μ : Measure ℝ} (hμ : μ ≪ volume) :
    ∀ᵐ v ∂μ, 1+r102ClockCharacter k v ≠ 0 := by
  apply hμ.ae_le
  change ∀ᵐ v ∂(volume : Measure ℝ), 1+r102ClockCharacter k v ≠ 0
  rw [ae_iff]
  have p := Set.countable_range (fun j : ℤ=>(Real.pi+j*(2*Real.pi))/(-(2*Real.pi*(k:ℝ))))
  apply measure_mono_null _ (p.measure_zero volume)
  simpa only [not_ne_iff] using r102_clock_character_zeros k hk

theorem r102_clock_modulation_multiplier_cancel (k : ℤ) (hk : k≠0)
    {μ : Measure ℝ} (hμ : μ ≪ volume) {F : ℝ→ℂ}
    (h : ∀ᵐ v ∂μ,(1+r102ClockCharacter k v)*F v=0) :
    F=ᵐ[μ] 0 := by
  filter_upwards [r102_clock_modulation_multiplier_ae_ne_zero k hk hμ,h] with v h0 hv
  exact (mul_eq_zero.mp hv).resolve_left h0

#print axioms SK.r102_two_pin_character
#print axioms SK.r102_clock_modulation_multiplier_ae_ne_zero
#print axioms SK.r102_clock_modulation_multiplier_cancel
end SK

