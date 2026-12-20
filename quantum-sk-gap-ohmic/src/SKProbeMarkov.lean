module
public import SKPressureTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def marker (β : ℝ) (K : Kern) (p : History n) :=
  Real.exp (n * inner ℝ K (Qblock β p))

theorem marker_int (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (g : Sample n) :
    Integrable (marker β K) (gibbsLoops (energy g) Γ β) := by
  have := gibbs_probability (energy g) hg hb.le
  refine Integrable.of_bound (measurable_const.mul (test_meas ..)).exp.aestronglyMeasurable
    (Real.exp (n*‖K‖)) ?_
  filter_upwards with p
  rw [marker,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p)))) (Nat.cast_nonneg n))

theorem marked_ratio (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (g : Sample n) :
    (∫ p, marker β K p ∂gibbsLoops (energy g) Γ β) =
      volumeZ Γ β 1 0 K g / volumeZ Γ β 1 0 0 g := by
  rw [eq_div_iff (volume_pos hg hb ..).ne',mul_comm]
  have e := congrArg (fun m => ∫ p, marker β K p ∂m) (physical_tilt hg hb g)
  have a := div_pos (partition_pos (basis (energy g) Γ) β)
    (partition_pos (basis (0 : Cube n → ℝ) Γ) β)
  rw [integral_withDensity_eq_integral_toReal_smul (expG_meas β g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_smul_measure,
    ENNReal.toReal_ofReal a.le,smul_eq_mul,free_partition,← marked_zero hg hb g] at e
  simpa only [markedZ,volumeZ,pathWeight,markTerm,expG,marker,one_mul,zero_mul,add_zero,
    Real.exp_add,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] using e.symm

theorem sample_probe (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (K : Kern)
    (w ε : ℝ) {u : ℝ} (hu : 0 < u) (g : Sample n)
    (h : samplePressure Γ β 1 0 g (u • probeMark hb w) - samplePressure Γ β 1 0 g 0 ≤
       u * (oscProbe β K w + ε/2)) :
    (gibbsLoops (energy g) Γ β).real (exceedProbe β K w ε n) ≤ Real.exp (-(n*(u*ε/2))) := by
  have := gibbs_probability (energy g) hg hb.le
  let B := u • probeMark hb w
  let L := Real.exp (n*(u*(oscProbe β K w + ε)))
  have hi := marker_int hg hb B g
  have m := mul_meas_ge_le_integral_of_nonneg (f := marker (n := n) β B) (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi L
  rw [marked_ratio hg hb,← Real.exp_log (volume_pos hg hb 1 0 B g),
    ← Real.exp_log (volume_pos hg hb 1 0 0 g),← Real.exp_sub] at m
  rw [← mul_le_mul_iff_right₀ (show 0 < L from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (show 0 ≤ L from (Real.exp_pos _).le)).trans (m.trans ?_)
  · intro p hp
    change oscProbe β K w + ε < oscProbe β (crossQ β p p) w at hp
    change L ≤ marker β B p
    rw [marker,show B = u • probeMark hb w from rfl,real_inner_smul_left,finite_probe]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp.le hu.le) (Nat.cast_nonneg n))
  · unfold L
    rw [← Real.exp_add,Real.exp_le_exp]
    rw [samplePressure,samplePressure,← sub_div,div_le_iff₀ (by positivity : (0:ℝ)<n)] at h
    unfold B
    linarith

-- REPORTS
end SK
end
end
#check SK.marker_int
#print axioms SK.marker_int
#check SK.marked_ratio
#print axioms SK.marked_ratio
#check SK.sample_probe
#print axioms SK.sample_probe
