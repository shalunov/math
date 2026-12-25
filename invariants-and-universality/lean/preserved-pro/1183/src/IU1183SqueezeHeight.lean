module
public import IU1183Cone
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Squeeze
set_option maxHeartbeats 1200000

/-- Piecewise affine change of height. The first slope is controlled
from below independently of the ray chosen. -/
def lower (g d t : ℝ) := max (g * t) (1 - (1 - t) / d)
def raise (g d s : ℝ) := min (s / g) (1 - d * (1 - s))

variable {g d : ℝ}

theorem lower_le (hg : 0 < g) (hd : 0 < d) (x y : ℝ) :
    lower g d x ≤ y ↔ x ≤ raise g d y := by
  rw [lower,raise,max_le_iff,le_min_iff,le_div_iff₀ hg,mul_comm g,
    sub_le_comm,le_div_iff₀ hd,mul_comm _ d,le_sub_comm]

theorem lower_lt (hg : 0 < g) (hd : 0 < d) (x y : ℝ) :
    lower g d x < y ↔ x < raise g d y := by
  rw [lower,raise,max_lt_iff,lt_min_iff,lt_div_iff₀ hg,mul_comm g,
    sub_lt_comm,lt_div_iff₀ hd,mul_comm _ d,lt_sub_comm]

theorem raise_lower (hg : 0 < g) (hd : 0 < d) (t : ℝ) :
    raise g d (lower g d t) = t := by
  refine le_antisymm (le_of_not_gt ?_) ((lower_le hg hd _ _).mp le_rfl)
  exact fun h => (lt_irrefl _) ((lower_lt hg hd _ _).mpr h)

theorem lower_raise (hg : 0 < g) (hd : 0 < d) (s : ℝ) :
    lower g d (raise g d s) = s := by
  refine le_antisymm ((lower_le hg hd _ _).mpr le_rfl) (le_of_not_gt ?_)
  exact fun h => (lt_irrefl _) ((lower_lt hg hd _ _).mp h)

theorem lower_bounds (hg : g ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g * t ≤ lower g d t ∧ lower g d t ≤ t := by
  refine ⟨le_max_left _ _,max_le (mul_le_of_le_one_left ht.1 hg.2) ?_⟩
  have h := (le_div_iff₀ hd.1).mpr (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hd.2)
  linarith

theorem raise_bounds (hg : g ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t ≤ raise g d t ∧ raise g d t ≤ 1 ∧ raise g d t ≤ t / g :=
  ⟨(lower_le hg.1 hd.1 _ _).mp (lower_bounds hg hd ht).2,
    (min_le_right _ _).trans (sub_le_self _ (mul_nonneg hd.1.le (sub_nonneg.mpr ht.2))),
    min_le_left _ _⟩

theorem lower_one (hd : d ∈ Ioc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    lower 1 d t = t :=
  le_antisymm (lower_bounds ⟨zero_lt_one,le_rfl⟩ hd ht).2
    ((one_mul t).symm.trans_le (le_max_left _ _))

theorem lower_small (hg : g ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : d ≤ 1 - t) :
    lower g d t ≤ g := by
  refine max_le (mul_le_of_le_one_right hg.1.le ht.2) ?_
  linarith [(one_le_div hd.1).mpr hm,hg.1]

#print axioms raise_lower
#print axioms lower_raise
#print axioms lower_bounds
#print axioms raise_bounds
#print axioms lower_small
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Squeeze
end

