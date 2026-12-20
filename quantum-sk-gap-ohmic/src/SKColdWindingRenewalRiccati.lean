module
public import SKColdWindingRenewalPowerSeries
public import SKColdWindingRenewalDerivative

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

theorem seriesRenewal_le_mass {F P : ℤ → ℝ≥0∞} {τ : ℝ≥0∞} (hτ : τ≤1) (z : ℤ) :
    seriesRenewal F P τ z ≤ mass F*(1-mass P)⁻¹ := by
  unfold seriesRenewal
  calc
    _ ≤ ∑' n : ℕ, mass F*(mass P)^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      have h1 : τ^n≤1 := pow_le_one₀ zero_le hτ
      have h2 : convolutionSteps F P n z≤mass F*(mass P)^n :=
        (ENNReal.le_tsum z).trans_eq (mass_convolutionSteps F P n)
      exact (mul_le_mul' h1 h2).trans_eq (one_mul _)
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

theorem seriesRenewal_bound_ne_top {F P : ℤ → ℝ≥0∞}
    (hF : mass F≠∞) (hP : mass P<1) :
    mass F*(1-mass P)⁻¹≠∞ :=
  ENNReal.mul_ne_top hF (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hP).ne')

theorem realSeriesRenewal_eq_toReal {F P : ℤ → ℝ≥0∞}
    (hF : mass F≠∞) (hP : mass P<1) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (z : ℤ) :
    realSeriesRenewal F P t z=(seriesRenewal F P (ENNReal.ofReal t) z).toReal := by
  let u := fun n : ℕ => (ENNReal.ofReal t)^n * convolutionSteps F P n z
  have htτ : ENNReal.ofReal t≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.2
  have hS : (∑' n : ℕ,u n)≠∞ :=
    ne_top_of_le_ne_top (seriesRenewal_bound_ne_top hF hP) (seriesRenewal_le_mass htτ z)
  let uR : ℕ → ℝ := fun n => (u n).toReal
  have hR : Summable uR := ENNReal.summable_toReal hS
  have hSplit : (∑' n : ℕ,uR n)=uR 0+(∑' n : ℕ,uR (n+1)) :=
    tsum_eq_zero_add' (f := uR) ((summable_nat_add_iff (f := uR) 1).mpr hR)
  have hC (n : ℕ) : u n≠∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (renewal_coefficient_finite hF (hP.trans (by norm_num : (1:ℝ≥0∞)<∞)).ne n z)
  change realSeriesRenewal F P t z=(∑' n : ℕ,u n).toReal
  calc
    _ = uR 0+(∑' n : ℕ,uR (n+1)) := by
      unfold realSeriesRenewal
      simp only [uR,u,convolutionSteps,pow_zero,one_mul,ENNReal.toReal_mul,
        ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.1]
    _ = (∑' n : ℕ,uR n) := hSplit.symm
    _ = _ := (ENNReal.tsum_toReal_eq hC).symm

/-- The genuine real derivative of the actual scalar-family renewal equals
its ordered quadratic convolution. The definition places h inside all three
physical kernels, so no factor h is added or removed here. -/
theorem realSeriesRenewal_riccati {F K : ℤ → ℝ≥0∞} (hF : mass F≠∞)
    (hP : mass (latticeConv K F)<1) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (z : ℤ) :
    let P := latticeConv K F
    let B := seriesRenewal F P (ENNReal.ofReal t)
    HasDerivAt (fun s => realSeriesRenewal F P s z)
      (latticeConv (latticeConv B K) B z).toReal t := by
  let P := latticeConv K F
  let B := seriesRenewal F P (ENNReal.ofReal t)
  change HasDerivAt (fun s => realSeriesRenewal F P s z)
    (latticeConv (latticeConv B K) B z).toReal t
  have hPf : mass P≠∞ := (hP.trans (by norm_num : (1:ℝ≥0∞)<∞)).ne
  have htAbs : |t|≤1 := (abs_of_nonneg ht.1).trans_le ht.2
  refine (realSeriesRenewal_hasDerivAt hF hP z htAbs).congr_deriv ?_
  rw [show latticeConv (latticeConv B K) B z = ∑' n : ℕ,
      ((n:ℝ≥0∞)+1)*(ENNReal.ofReal t)^n*convolutionSteps F P (n+1) z from
        renewal_riccati_series F K (ENNReal.ofReal t) z]
  have hn (n : ℕ) : ((n:ℝ≥0∞)+1)≠∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n,ENNReal.one_ne_top⟩
  have hfin (n : ℕ) : ((n:ℝ≥0∞)+1)*(ENNReal.ofReal t)^n*
      convolutionSteps F P (n+1) z≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (hn n) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (renewal_coefficient_finite hF hPf (n+1) z)
  rw [ENNReal.tsum_toReal_eq hfin]
  apply tsum_congr
  intro n
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add
    (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,ENNReal.toReal_natCast,
    ENNReal.toReal_one,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.1]

end SKCold.Winding
end
#print axioms SKCold.Winding.realSeriesRenewal_eq_toReal
#print axioms SKCold.Winding.realSeriesRenewal_riccati
