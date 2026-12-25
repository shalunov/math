module
public import IU1183SqueezeRay
@[expose] public section
open Set Filter Topology
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
set_option maxHeartbeats 1200000

/-- Average with mesh d, using the remaining fraction at the last sample. -/
def blend (d : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (min (((n:ℝ)+1)*d) 1 - min ((n:ℝ)*d) 1) * u n

private def weight (d : ℝ) (n : ℕ) :=
  min (((n:ℝ)+1)*d) 1 - min ((n:ℝ)*d) 1

private theorem weight_nonneg {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 ≤ weight d n := by
  apply sub_nonneg.mpr
  exact min_le_min (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le) le_rfl

private theorem weight_sum (d : ℝ) (k : ℕ) :
    ∑ n ∈ Finset.range k, weight d n = min ((k:ℝ)*d) 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih,weight,Nat.cast_succ,add_sub_cancel]

private theorem blend_cut {d : ℝ} (hd : 0 < d) (u : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ (k:ℝ)*d) :
    blend d u = ∑ n ∈ Finset.range k, weight d n * u n := by
  change (∑' n, weight d n * u n) = _
  apply tsum_eq_sum
  intro n hn
  have hkn : k ≤ n := le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  have he : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have h : 1 ≤ (n:ℝ)*d := hk.trans (mul_le_mul_of_nonneg_right he hd.le)
  have h' : 1 ≤ ((n:ℝ)+1)*d := h.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le)
  rw [weight,min_eq_right h,min_eq_right h',sub_self,zero_mul]

theorem blend_const {d : ℝ} (hd : 0 < d) (a : ℝ) : blend d (fun _ => a) = a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d)
  have h : 1 ≤ (k:ℝ)*d := ((div_lt_iff₀ hd).mp hk).le
  rw [blend_cut hd _ h,← Finset.sum_mul,weight_sum,min_eq_right h,one_mul]

theorem blend_mono {d : ℝ} (hd : 0 < d) {u v : ℕ → ℝ} (h : ∀ n, u n ≤ v n) :
    blend d u ≤ blend d v := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d)
  have h' : 1 ≤ (k:ℝ)*d := ((div_lt_iff₀ hd).mp hk).le
  rw [blend_cut hd _ h',blend_cut hd _ h']
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n) (weight_nonneg hd n)

theorem blend_bounds {d : ℝ} (hd : 0 < d) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Icc (0:ℝ) 1) : blend d u ∈ Icc (0:ℝ) 1 :=
  ⟨(blend_const hd 0).symm.trans_le (blend_mono hd fun n => (hu n).1),
   (blend_mono hd fun n => (hu n).2).trans_eq (blend_const hd 1)⟩

/-- Positive mesh gives a common finite cutoff in a whole neighborhood. -/
theorem continuousAt_blend {X : Type*} [TopologicalSpace X] {d : X → ℝ} {u : ℕ → X → ℝ}
    {x : X} (hd : 0 < d x) (cd : ContinuousAt d x) (cu : ∀ n, ContinuousAt (u n) x) :
    ContinuousAt (fun y => blend (d y) (fun n => u n y)) x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d x)
  have h : 1 < (k:ℝ)*d x := (div_lt_iff₀ hd).mp hk
  have hk' : ContinuousAt (fun y => (k:ℝ)*d y) x := continuousAt_const.mul cd
  have hc : ContinuousAt (fun y => ∑ n ∈ Finset.range k, weight (d y) n * u n y) x := by
    apply tendsto_finsetSum
    intro n _
    have hw : ContinuousAt (fun y => weight (d y) n) x :=
      ((continuousAt_const.mul cd).min continuousAt_const).sub
        ((continuousAt_const.mul cd).min continuousAt_const)
    exact hw.mul (cu n)
  apply hc.congr_of_eventuallyEq
  filter_upwards [cd.eventually (lt_mem_nhds hd), hk'.eventually (lt_mem_nhds h)]
    with y hy hy'
  exact blend_cut hy _ (le_of_lt hy')

private theorem blend_initial (d : ℝ) (k : ℕ) :
    blend d (fun n => if n < k then 1 else 0) = min ((k:ℝ)*d) 1 := by
  refine Eq.trans ?_ (weight_sum d k)
  change (∑' n, weight d n * (if n < k then 1 else 0)) = _
  rw [tsum_eq_sum (s := Finset.range k) (fun n hn => by
    have h : ¬n < k := fun he => hn (Finset.mem_range.mpr he)
    rw [ite_eq_right h,mul_zero])]
  exact Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_range.mp hn),mul_one]

/-- At most two samples lie between the initial ones and the final zeros. -/
theorem blend_range {d : ℝ} (hd : 0 < d) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (k : ℕ) (h1 : ∀ n, n < k → u n = 1) (h0 : ∀ n, k+2 ≤ n → u n = 0) :
    min ((k:ℝ)*d) 1 ≤ blend d u ∧ blend d u ≤ min ((k:ℝ)*d) 1 + 2*d := by
  constructor
  · rw [← blend_initial d k]
    apply blend_mono hd
    intro n
    split
    · exact le_of_eq (h1 _ ‹_›).symm
    · exact (hu n).1
  have h : blend d u ≤ min (((k+2:ℕ):ℝ)*d) 1 := by
    rw [← blend_initial d (k+2)]
    apply blend_mono hd
    intro n
    split
    · exact (hu n).2
    · exact le_of_eq (h0 _ (le_of_not_gt ‹_›))
  refine h.trans ?_
  rw [← min_add_add_right]
  push_cast
  exact min_le_min (by linarith) (by linarith)

#print axioms blend_const
#print axioms blend_mono
#print axioms blend_bounds
#print axioms continuousAt_blend
#print axioms blend_range
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
