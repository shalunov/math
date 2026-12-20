module
public import SKGridSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

theorem box_diff {m : ℕ} {i : Cell m} {x : ℝ} (hx : x ∈ box β i) :
    |x-lo β i| ≤ widthD β m := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact (sub_le_sub hx.2 (le_refl (lo β i))).trans_eq (by unfold hi lo node;push_cast;ring)

theorem tube_uniform (hg : 0 ≤ Γ) (hz : GridGood Γ hb z)
    {m : ℕ} {δ : ℝ} (hn : 0 < n) (p : History n) (h : valid β 0 p.count p.tape)
    (e : observeGrid β p ∈ tubeGrid hb z m δ)
    (c : p ∉ excessive β m n (Γ*widthD β m+δ))
    {t v : ℝ} (ht : t ∈ Icc 0 β) (hv : v ∈ Icc 0 β) :
    |Q p t v - limitQ Γ hb z t v| ≤ 8*(Γ*widthD β m) + 5*δ := by
  let i := cellIndex β m t
  let j := cellIndex β m v
  have it : t ∈ box β i := index_spec m ht
  have jv : v ∈ box β j := index_spec m hv
  have cap (k : Cell m) :
      (Jumps (Ioc (lo β k) (hi β k)) p:ℝ) ≤ n*(Γ*widthD β m+δ) :=
    le_of_not_gt fun w => c (Set.mem_iUnion.mpr ⟨k,w⟩)
  have a := cell_change hn p h it (Set.left_mem_Icc.mpr (endpoints hb i).2.1.le) (cap i) v
  have b := cell_change hn p h jv (Set.left_mem_Icc.mpr (endpoints hb j).2.1.le) (cap j) (lo β i)
  rw [Q_symm _ v,Q_symm _ (lo β j)] at b
  have r : |Q p (lo β i) (lo β j) - limitQ Γ hb z (lo β i) (lo β j)| < δ := by
    have u := Set.mem_iInter₂.mp e i j
    change |Q p (lo β i) (lo β j) - readQ z (lTick hb i) (lTick hb j)| < δ at u
    rw [realized hg hz] at u
    exact u
  have l := (limitQ_lip hg hb z t (lo β i) v).1.trans
    (mul_le_mul_of_nonneg_left (box_diff it) (by positivity))
  have d := (limitQ_lip hg hb z v (lo β j) (lo β i)).2.trans
    (mul_le_mul_of_nonneg_left (box_diff jv) (by positivity))
  rw [abs_le] at a b l d ⊢
  rw [abs_lt] at r
  constructor <;> linarith

theorem tube_probe (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) (w : ℝ)
    {m : ℕ} {δ : ℝ} (hn : 0 < n) (p : History n) (h : valid β 0 p.count p.tape)
    (e : observeGrid β p ∈ tubeGrid hb z m δ)
    (c : p ∉ excessive β m n (Γ*widthD β m+δ)) :
    |oscProbe β (unitProfile Γ hb z) w - oscProbe β (crossQ β p p) w| ≤
      8*(Γ*widthD β m) + 5*δ := by
  have a : MemLp (oscillator β w) 2 clock2 := MemLp.of_bound
    ((osc_joint β).comp ((continuous_const (y := w)).prodMk continuous_id)).aestronglyMeasurable 1
    ((osc_bound hb).mono fun _ q => q w)
  have i := a.integrable_mul (profile_mem hg hz)
  have j := a.integrable_mul (cross_mem β p p)
  unfold oscProbe
  erw [← integral_sub i j]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 8*(Γ*widthD β m)+5*δ) ?_).trans_eq (by simp)
  filter_upwards [ae_clock,osc_bound hb] with y hy h'
  simp only [Pi.mul_apply,← mul_sub,norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (h' w))
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact tube_uniform hg hz hn p h e c (clock_duration hb hy.1) (clock_duration hb hy.2)

-- REPORTS
end SK
end
end
#check SK.box_diff
#print axioms SK.box_diff
#check SK.tube_uniform
#print axioms SK.tube_uniform
#check SK.tube_probe
#print axioms SK.tube_probe
