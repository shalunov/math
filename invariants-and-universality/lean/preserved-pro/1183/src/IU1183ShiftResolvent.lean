module
public import IU1183ShiftSplit
import Mathlib.Topology.MetricSpace.Contracting
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

namespace Shift
open scoped NNReal
abbrev Depth := Ici (0:ℝ)
def a (s : Depth) : ℝ := 1 / (1 + s.val)
def b (s : Depth) : ℝ := Real.sqrt (1 - a s ^ 2)

theorem a_pos (s : Depth) : 0 < a s := by
  have : 0 ≤ s.val := s.property
  exact one_div_pos.mpr (by linarith)

theorem a_zero (s : Depth) (hs : s.val = 0) : a s = 1 := by simp [a,hs]
theorem b_zero (s : Depth) (hs : s.val = 0) : b s = 0 := by simp [b,a_zero s hs]

theorem a_lt_one {s : Depth} (hs : 0 < s.val) : a s < 1 := by
  exact (div_lt_iff₀ (by linarith : 0 < 1+s.val)).mpr (by linarith)

theorem a_le_one (s : Depth) : a s ≤ 1 := by
  rcases s.property.eq_or_lt with h|h
  · exact (a_zero s h.symm).le
  · exact (a_lt_one h).le

theorem b_pos {s : Depth} (hs : 0 < s.val) : 0 < b s := by
  apply Real.sqrt_pos.2
  nlinarith [a_pos s,a_lt_one hs]

theorem a_cont : Continuous a := by
  exact continuous_const.div (continuous_const.add continuous_subtype_val)
    (fun s => by linarith [show 0 ≤ s.val from s.property])

theorem b_cont : Continuous b := (continuous_const.sub (a_cont.pow 2)).sqrt

namespace Splitting
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : Splitting H)
theorem split_dist (x y : H) : dist x y ^ 2 =
    dist (L.D x) (L.D y) ^ 2 + dist (L.P x) (L.P y) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact L.norm _

def src (s : Depth) (q : H) := q - a s • L.D q
def dst (s : Depth) (q : H) := (a s • q - L.D q,b s • L.P q)

theorem energy (s : Depth) (q : H) :
    ‖L.src s q‖ ^ 2 = ‖(L.dst s q).1‖ ^ 2 + ‖(L.dst s q).2‖ ^ 2 := by
  have hb : b s ^ 2 = 1 - a s ^ 2 :=
    Real.sq_sqrt (by nlinarith [a_pos s,a_le_one s])
  unfold src dst
  simp only [norm_sub_sq_real,real_inner_smul_right,real_inner_smul_left,norm_smul,
    Real.norm_of_nonneg (a_pos s).le,Real.norm_of_nonneg (show 0 ≤ b s from Real.sqrt_nonneg _)]
  rw [L.norm q,mul_pow (a s) ‖q‖,L.norm q,mul_pow (b s),hb]
  ring

theorem metric (s : Depth) (q r : H) :
    dist (L.src s q) (L.src s r) ^ 2 =
      dist (L.dst s q).1 (L.dst s r).1 ^ 2 +
      dist (L.dst s q).2 (L.dst s r).2 ^ 2 := by
  have h := L.energy s (q-r)
  simp only [src,dst,map_sub,smul_sub] at h
  rw [sub_sub_sub_comm q, sub_sub_sub_comm (a s • q)] at h
  simp only [dist_eq_norm,src,dst]
  exact h

variable [CompleteSpace H]
theorem src_bij {s : Depth} (hs : 0 < s.val) : Bijective (L.src s) := by
  have fixed (h : H) : ∃! q, L.src s q = h := by
    let f : H → H := fun q => h + a s • L.D q
    have hc : ContractingWith (⟨a s,(a_pos s).le⟩ : ℝ≥0) f := by
      refine ⟨NNReal.coe_lt_one.mp (a_lt_one hs),lipschitzWith_iff_dist_le_mul.mpr ?_⟩
      intro x y
      unfold f
      rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg (a_pos s).le]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [L.split_dist x y,dist_nonneg (x:=x) (y:=y),sq_nonneg (dist (L.P x) (L.P y))])
        (a_pos s).le
    refine ⟨_,sub_eq_iff_eq_add.mpr hc.fixedPoint_isFixedPt.eq.symm,?_⟩
    intro q hq
    exact hc.fixedPoint_unique (sub_eq_iff_eq_add.mp hq).symm
  exact ⟨fun x y h => (fixed _).unique h rfl,fun h => (fixed h).exists⟩

theorem dst_surj {s : Depth} (hs : 0 < s.val) : Surjective (L.dst s) := by
  rintro ⟨x,y⟩
  choose f hD hP using fun q : H => L.onto (a s • q-x) ((b s)⁻¹ • y)
  have hc : ContractingWith (⟨a s,(a_pos s).le⟩ : ℝ≥0) f := by
    refine ⟨NNReal.coe_lt_one.mp (a_lt_one hs),lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro q r
    have hd := L.split_dist (f q) (f r)
    rw [hD,hD,hP,hP,dist_self,dist_sub_right,dist_smul₀,Real.norm_of_nonneg (a_pos s).le] at hd
    change dist (f q) (f r) ≤ a s * dist q r
    nlinarith [mul_nonneg (a_pos s).le (dist_nonneg (x:=q) (y:=r))]
  let q := ContractingWith.fixedPoint f hc
  have hq : f q = q := hc.fixedPoint_isFixedPt
  refine ⟨q, Prod.ext ?_ ?_⟩
  · change a s • q - L.D q = x
    rw [show L.D q = a s • q - x from (congrArg L.D hq).symm.trans (hD q),sub_sub_cancel]
  · change b s • L.P q = y
    rw [show L.P q = _ from (congrArg L.P hq).symm.trans (hP q),smul_inv_smul₀ (b_pos hs).ne']

end Splitting
#print axioms Splitting.metric
#print axioms Splitting.src_bij
#print axioms Splitting.dst_surj
end Shift
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

