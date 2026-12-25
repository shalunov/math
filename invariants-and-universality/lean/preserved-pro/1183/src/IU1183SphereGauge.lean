module
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

def length (i : I) : ℝ := Function.extend e (fun n => (n:ℝ) + 1) (fun _ => 1) i

theorem length_nat (n) : length e (e n) = (n:ℝ) + 1 :=
  e.injective.extend_apply _ _ _

theorem length_ge (i) : 1 ≤ length e i := by
  by_cases hi : ∃ n, e n = i
  · obtain ⟨n,rfl⟩ := hi
    rw [length_nat]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · rw [length,extend_apply' _ _ _ hi]

def wt (i : I) := 2 * length e i ^ 2

theorem wt_ge (i) : 1 ≤ wt e i := by
  unfold wt
  nlinarith [length_ge e i]

theorem wt_pos (i) : 0 < wt e i := zero_lt_one.trans_le (wt_ge e i)

/-- Weaker norm in which an escaping path will be Cauchy. -/
def gauge (x : ℓ²(I,ℝ)) : ℝ := sSup (range (fun i => |x i| / wt e i))

theorem entry_le (x : ℓ²(I,ℝ)) (i : I) : |x i| / wt e i ≤ ‖x‖ := by
  refine (div_le_self (abs_nonneg _) (wt_ge e i)).trans ?_
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by norm_num) x i

theorem le_gauge (x : ℓ²(I,ℝ)) (i : I) : |x i| / wt e i ≤ gauge e x :=
  le_csSup ⟨‖x‖,forall_mem_range.mpr (entry_le e x)⟩ (mem_range_self i)

theorem gauge_nonneg (x : ℓ²(I,ℝ)) : 0 ≤ gauge e x :=
  (div_nonneg (abs_nonneg _) (wt_pos e _).le).trans (le_gauge e x (e 0))

theorem gauge_zero : gauge e 0 = 0 := by
  refine le_antisymm ?_ (gauge_nonneg e _)
  apply Real.sSup_le _ le_rfl
  exact forall_mem_range.mpr (fun i => (entry_le e 0 i).trans_eq (norm_zero))

theorem gauge_pos {x : ℓ²(I,ℝ)} (hx : x ≠ 0) : 0 < gauge e x := by
  have : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (lp.ext (funext h))
  obtain ⟨i,hi⟩ := this
  exact (div_pos (abs_pos.mpr hi) (wt_pos e i)).trans_le (le_gauge e x i)

theorem gauge_le_add {x y : ℓ²(I,ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| / wt e i ≤ r) :
    gauge e x ≤ gauge e y + r := by
  apply Real.sSup_le _ (add_nonneg (gauge_nonneg e y) hr)
  rw [forall_mem_range]
  intro i
  have ht := div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub (x i) (y i)) (wt_pos e i).le
  rw [sub_div] at ht
  exact (sub_le_iff_le_add'.mp (ht.trans (h i))).trans (add_le_add_left (le_gauge e y i) r)

theorem gauge_dist (x y : ℓ²(I,ℝ)) : gauge e x ≤ gauge e y + dist x y := by
  rw [dist_eq_norm]
  apply gauge_le_add e (norm_nonneg _)
  intro i
  simpa only [lp.coeFn_sub,Pi.sub_apply] using entry_le e (x-y) i

theorem cont_gauge : Continuous (gauge e) :=
  (LipschitzWith.of_le_add (gauge_dist e)).continuous

theorem gauge_smul (x : ℓ²(I,ℝ)) {r : ℝ} (hr : 0 < r) : gauge e (r • x) = r * gauge e x := by
  have he (i) : |(r • x) i| / wt e i = r * (|x i| / wt e i) := by
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr,mul_div_assoc]
  refine le_antisymm (Real.sSup_le ?_ (mul_nonneg hr.le (gauge_nonneg e x))) ?_
  · exact forall_mem_range.mpr fun i => (he i).trans_le (mul_le_mul_of_nonneg_left (le_gauge e x i) hr.le)
  rw [mul_comm,← le_div_iff₀ hr]
  refine Real.sSup_le ?_ (div_nonneg (gauge_nonneg e _) hr.le)
  exact forall_mem_range.mpr fun i => (le_div_iff₀ hr).mpr
    ((mul_comm _ _).trans_le ((he i).symm.trans_le (le_gauge _ _ _)))

#print axioms gauge_pos
#print axioms cont_gauge
#print axioms gauge_smul
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
