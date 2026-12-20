module
public import SKColdWindingRenewalAlgebra
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

def realSeriesRenewal (F P : ℤ → ℝ≥0∞) (t : ℝ) (z : ℤ) : ℝ :=
  (F z).toReal + ∑' n : ℕ, t^(n+1)*(convolutionSteps F P (n+1) z).toReal

theorem renewal_coefficient_finite {F P : ℤ → ℝ≥0∞}
    (hF : mass F≠∞) (hP : mass P≠∞) (n : ℕ) (z : ℤ) :
    convolutionSteps F P n z≠∞ := by
  have hM : mass (convolutionSteps F P n)≠∞ := by
    rw [mass_convolutionSteps]
    exact ENNReal.mul_ne_top hF (ENNReal.pow_ne_top hP)
  exact ne_top_of_le_ne_top hM (ENNReal.le_tsum z)

theorem renewal_coefficient_re_bound {F P : ℤ → ℝ≥0∞}
    (hF : mass F≠∞) (hP : mass P≠∞) (n : ℕ) (z : ℤ) :
    (convolutionSteps F P n z).toReal ≤ (mass F).toReal*(mass P).toReal^n := by
  have hM : convolutionSteps F P n z ≤ mass F*(mass P)^n :=
    (ENNReal.le_tsum z).trans_eq (mass_convolutionSteps F P n)
  have hR : mass F*(mass P)^n≠∞ := ENNReal.mul_ne_top hF (ENNReal.pow_ne_top hP)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow] using
    (ENNReal.toReal_le_toReal (renewal_coefficient_finite hF hP n z) hR).mpr hM

/-- Actual real regularity of the source renewal, on a neighborhood of the
entire interpolation t∈[0,1]. Strictly summable derivative majorants follow
from the actual physical contraction margin; no uniform derivative input is
assumed. -/
theorem realSeriesRenewal_hasDerivAt {F P : ℤ → ℝ≥0∞}
    (hF : mass F≠∞) (hP : mass P<1) (z : ℤ) {t : ℝ} (ht : |t|≤1) :
    HasDerivAt (fun x => realSeriesRenewal F P x z)
      (∑' n : ℕ,((n:ℝ)+1)*t^n*(convolutionSteps F P (n+1) z).toReal) t := by
  let A := (mass F).toReal
  let ρ := (mass P).toReal
  let R := 2/(1+ρ)
  have hPf : mass P≠∞ := (hP.trans (by norm_num : (1:ℝ≥0∞)<∞)).ne
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hρ : 0≤ρ := ENNReal.toReal_nonneg
  have hρ₁ : ρ<1 := by
    simpa only [ρ,ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hPf ENNReal.one_ne_top).mpr hP
  have hp : 0<1+ρ := by linarith
  have hR : 1<R := (lt_div_iff₀ hp).mpr (by linarith)
  have hR0 : 0<R := zero_lt_one.trans hR
  have hnorm : ‖R*ρ‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hR0.le hρ)]
    dsimp [R]
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hp).mpr (by linarith)
  let g := fun (n : ℕ) (x : ℝ) => x^(n+1)*(convolutionSteps F P (n+1) z).toReal
  let g' := fun (n : ℕ) (x : ℝ) =>
    ((n:ℝ)+1)*x^n*(convolutionSteps F P (n+1) z).toReal
  let u := fun n : ℕ => (A*ρ)*(((n:ℝ)+1)*(R*ρ)^n)
  have hu : Summable u := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h₂ := summable_geometric_of_norm_lt_one hnorm
    simpa only [u,pow_one,add_mul,one_mul] using (h₁.add h₂).mul_left (A*ρ)
  have hg (n : ℕ) (x : ℝ) : HasDerivAt (g n) (g' n x) x := by
    simpa only [g,g',Nat.cast_succ,Nat.add_sub_cancel] using
      (hasDerivAt_pow (n+1) x).mul_const (convolutionSteps F P (n+1) z).toReal
  have hgb (n : ℕ) (x : ℝ) (hx : x∈Ioo (-R) R) : ‖g' n x‖≤u n := by
    have hxR : |x|≤R := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    simp only [g',Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0≤(convolutionSteps F P (n+1) z).toReal)]
    calc
      _ ≤ ((n:ℝ)+1)*R^n*(A*ρ^(n+1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxR _) (by positivity))
          (renewal_coefficient_re_bound hF hPf (n+1) z) ENNReal.toReal_nonneg (by positivity)
      _ = _ := by unfold u; rw [mul_pow,pow_succ]; ring
  have hz0 : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR0⟩
  have hg0 : Summable fun n => g n 0 := by simp [g]
  have htx : t∈Ioo (-R) R := ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
  have hh := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n x _ => hg n x) hgb hz0 hg0 htx
  exact hh.const_add (F z).toReal

end SKCold.Winding
end
#print axioms SKCold.Winding.realSeriesRenewal_hasDerivAt
