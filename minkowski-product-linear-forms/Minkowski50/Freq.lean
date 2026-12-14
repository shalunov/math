module

public import Minkowski50.DiffEnergy
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50FreqMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50FreqHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50FreqProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}

abbrev Freq (n : ℕ) := Fin n → ℤ
def kz (k : Freq n) : Vec n := fun i => (k i:ℝ)
def freq (A : Mat n) (k : Freq n) : Euc n := eImage (dual A) (kz k)
def phase (z : ℝ) : ℂ := Complex.exp (z * Complex.I)

lemma mFourier_vec (k : Freq n) (x : Vec n) :
    mFourier k (circle x) = phase (2*π*(kz k ⬝ᵥ x)) := by
  simp only [mFourier,circle,ContinuousMap.coe_mk, fourier_coe_apply,phase,dotProduct,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  refine prod_congr rfl ?_
  intro i _
  simp only [kz,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_ofNat,div_one]
  congr 1
  ring

lemma character_add (k : Freq n) (x y : Tor n) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  obtain ⟨x,rfl⟩ := quotient_circle.surjective x
  obtain ⟨y,rfl⟩ := quotient_circle.surjective y
  rw [← circle_add,mFourier_vec,mFourier_vec,mFourier_vec,dotProduct_add,mul_add]
  simp [phase,add_mul,Complex.exp_add]

lemma character_zero (k : Freq n) : mFourier k 0 = 1 := by
  simp [mFourier]

lemma character_shift (A : Mat n) (k : Freq n) (i : Fin n) (h : ℝ) :
    mFourier k (shift A i h) = phase (2*π*(freq A k i)*h) := by
  rw [shift,mFourier_vec,dotProduct_mulVec,← mulVec_transpose, dotProduct_single,← mul_assoc]
  rfl

lemma character_physical (A : Mat n) (k : Freq n) (x : Vec n) :
    mFourier k (circle (A⁻¹ *ᵥ x)) = phase (2*π*⟪freq A k,WithLp.toLp 2 x⟫) := by
  rw [mFourier_vec,dotProduct_mulVec,← mulVec_transpose]
  simp only [PiLp.inner_apply,Real.inner_apply, freq,eImage,dual]
  simp [dotProduct,mul_comm]

lemma hm_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Tor n → G} (hf : Continuous f) : Integrable f (μ n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma coeff_shift (f : Tor n → ℂ) (t : Tor n) (k : Freq n) :
    mFourierCoeff (fun x => f (x+t)) k = mFourier k t * mFourierCoeff f k := by
  change (∫ x, mFourier (-k) x * f (x+t) ∂μ n) = mFourier k t *
    ∫ x, mFourier (-k) x * f x ∂μ n
  rw [← integral_add_right_eq_self (μ:=μ n) (fun x=>mFourier (-k) x * f x) t,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [character_add,← mul_assoc,← mul_assoc,mul_comm (mFourier k t) (mFourier (-k) x),
    mul_assoc (mFourier (-k) x),← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply,
    mul_one]

end Inhomogeneous
end
