module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem volume_ltwo (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (l a : ℝ) (K : Kern) :
    MemLp (fun g : Sample n => samplePressure Γ β l a g K) 2 (disorder n) := by
  have h : MemLp (fun g => sizeD (energy g)) 2 (disorder n) := by
    unfold sizeD energy
    exact memLp_finsetSum _ fun x _ =>
      ((memLp_finsetSum _ fun p _ => (ltwo p).mul_const (bond x p)).const_mul _).abs
  have i : MemLp (fun g => Real.log (volumeZ Γ β l a K g)) 2 (disorder n) :=
    (((h.const_mul β).const_mul |l|).add (memLp_const (n * (‖K‖ + |a|)))).mono'
      (volume_meas hg hb n l a K).log.aestronglyMeasurable
      (Eventually.of_forall fun g => by rw [Real.norm_eq_abs];exact log_volume_bound hg hb l a K g)
  simpa only [samplePressure,div_eq_mul_inv] using i.mul_const (n:ℝ)⁻¹

theorem one_bond_change (hb : 0 < β) (x y : Sample n) (e : Bond n)
    (eq : ∀ i, i ≠ e → x i = y i) (p : History n) :
    |Gaction β x p - Gaction β y p| ≤ β / Real.sqrt (2*n) * |x e - y e| := by
  rw [Gaction,Gaction,linear,linear,← Finset.sum_sub_distrib,Finset.sum_eq_single e]
  · rw [← mul_sub,abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [action_coeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β / Real.sqrt (2*n))]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul,abs_spin,abs_spin,mul_one]
  · intro i _ hi;rw [eq i hi,sub_self]
  · simp

theorem edge_pressure (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (a : ℝ) (K : Kern) :
    EdgeBound (fun g : Sample n => samplePressure Γ β 1 a g K) (β / Real.sqrt (2*n) / n) := by
  intro x y e eq
  dsimp only [samplePressure]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<n),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor <;> apply compare_log hg hb <;> intro p <;>
    linarith [(abs_le.mp (one_bond_change hb x y e eq p)).1,
      (abs_le.mp (one_bond_change hb x y e eq p)).2]

def fluct (Γ β : ℝ) (K : Kern) (g : Sample n) :=
  samplePressure Γ β 1 0 g K - physicalPressure n Γ β K

def centeredMark (Γ β a : ℝ) (K : Kern) (g : Sample n) :=
  samplePressure Γ β 1 a g K - quenched n Γ β 1 a K

theorem finite_variance (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (a : ℝ) (K : Kern) :
    (∫ g, centeredMark Γ β a K g ^ 2 ∂disorder n) ≤ β^2 / n := by
  refine (independent_variance (volume_ltwo hg hb _ _ _ _) (edge_pressure hg hb hn a K)).trans_eq ?_
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp


def fluctEvent (Γ β : ℝ) (K : Kern) (δ : ℝ) (n : ℕ) :=
  {g : Sample n | δ ≤ |fluct Γ β K g|}

theorem fluct_meas (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (δ : ℝ) (n : ℕ) :
    MeasurableSet (fluctEvent Γ β K δ n) :=
  measurableSet_le measurable_const ((((volume_meas hg hb n 1 0 K).log.div_const _).sub
    measurable_const).abs)

theorem self_averaging (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (disorder n).real (fluctEvent Γ β K δ n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => β^2 / (n:ℝ) / δ^2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_nhds (x := β^2) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (δ^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have i : MemLp (fluct Γ β K) 2 (disorder n) :=
    (volume_ltwo hg hb n 1 0 K).sub (memLp_const _)
  have b := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun g => sq_nonneg _)
    ((memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i) (δ^2)
  rw [le_div_iff₀' (by positivity : 0 < δ^2)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)) (b.trans (finite_variance hg hb hn 0 K))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro g hg'
  exact (pow_le_pow_left₀ hd.le (show δ ≤ |fluct Γ β K g| from hg') 2).trans_eq (sq_abs _)

-- REPORTS
end SK
end
end
#check SK.volume_ltwo
#print axioms SK.volume_ltwo
#check SK.one_bond_change
#print axioms SK.one_bond_change
#check SK.edge_pressure
#print axioms SK.edge_pressure
#check SK.finite_variance
#print axioms SK.finite_variance
#check SK.fluct_meas
#print axioms SK.fluct_meas
#check SK.self_averaging
#print axioms SK.self_averaging
