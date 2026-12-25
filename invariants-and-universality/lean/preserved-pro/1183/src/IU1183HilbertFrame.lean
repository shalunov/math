module
public import IU1183HilbertCutoff
import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

variable {D : Type v} [TopologicalSpace D] {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

private def hat (n : ℕ) (s : ℝ) := max 0 (1 - |s - n|)

private theorem hat_zero (n : ℕ) (s : ℝ) (h : s + 1 ≤ n ∨ n + (1:ℝ) ≤ s) :
    hat n s = 0 := by
  apply max_eq_left
  rcases h with h | h
  · linarith [neg_le_abs (s - n)]
  · linarith [le_abs_self (s - n)]

/-- Linear interpolation along a continuously varying cutoff. -/
theorem polygon (F : ℕ → D → H) (cf : ∀ n, Continuous (F n))
    (t : D → ℝ) (ct : Continuous t) (pt : ∀ x, 0 ≤ t x) :
    ∃ g : D → H, Continuous g ∧ ∀ x, ∃ k : ℕ, t x < k + (1:ℝ) ∧
      ∃ r ∈ Icc (0:ℝ) 1, g x = (1-r) • F k x + r • F (k+1) x := by
  let f (n : ℕ) (x : D) := hat n (t x) • F n x
  have hf (n) : Continuous (f n) :=
    (continuous_const.max (continuous_const.sub (ct.sub continuous_const).abs)).smul (cf n)
  refine ⟨fun x => ∑' n, f n x,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    obtain ⟨k,hk⟩ := exists_nat_gt (t x + 1)
    have hc : Continuous (fun z => ∑ n ∈ Finset.range k, f n z) :=
      continuous_finsetSum _ (fun n _ => hf n)
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [((ct.add continuous_const).continuousAt (x := x)).eventually (gt_mem_nhds hk)]
      with z hz
    apply tsum_eq_sum
    intro n hn
    have h : k ≤ n := le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    have hz' : t z + 1 < (k:ℝ) := hz
    unfold f
    rw [hat_zero _ _ (Or.inl (hz'.le.trans (Nat.cast_le.mpr h))),zero_smul]
  intro x
  let k := ⌊t x⌋₊
  have hk : (k:ℝ) ≤ t x := Nat.floor_le (pt x)
  have hk' : t x < k + (1:ℝ) := Nat.lt_floor_add_one _
  refine ⟨k,hk',t x-k,⟨sub_nonneg.mpr hk,by linarith⟩,?_⟩
  have he : hat k (t x) = 1 - (t x - k) := by
    unfold hat
    rw [abs_of_nonneg (sub_nonneg.mpr hk),max_eq_right (by linarith)]
  have he' : hat (k+1) (t x) = t x - k := by
    unfold hat
    rw [Nat.cast_succ,abs_of_neg (by linarith),max_eq_right (by linarith)]
    ring
  change (∑' n, f n x) = _
  rw [tsum_eq_sum (s := {k,k+1})]
  · rw [Finset.sum_pair (by omega : k ≠ k+1)]
    unfold f
    rw [he,he']
  intro n hn
  have h : t x + 1 ≤ n ∨ n + (1:ℝ) ≤ t x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases (show k+2 ≤ n ∨ n+1 ≤ k by omega) with h | h
    · left
      have h' : (k:ℝ) + 2 ≤ n := by exact_mod_cast h
      linarith
    · exact Or.inr (le_trans (by exact_mod_cast h : (n:ℝ) + 1 ≤ k) hk)
  unfold f
  rw [hat_zero _ _ h,zero_smul]

variable [CompleteSpace H]

/-- A geometric tail in the direction of the unit code. -/
theorem tail_map (b : D → H) (hb : Continuous b) (hu : ∀ x, ‖b x‖ = 1) (k : ℕ) :
    ∃ T : D → Blocks H, Continuous T ∧ (∀ x, ‖T x‖ ≤ 2) ∧
      ∀ x j, k ≤ j → T x j = (1/2:ℝ)^(j-k) • b x := by
  let c (n : ℕ) := (1/2:ℝ)^n
  have hc (n) : 0 < c n := by unfold c; positivity
  have hs : Summable c := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let F (n : ℕ) (x : D) := c n • slot (k+n) (b x)
  have hF (n) : Continuous (F n) :=
    (continuous_const (y := c n)).smul ((slot_iso (k+n)).continuous.comp hb)
  have bound (n x) : ‖F n x‖ ≤ c n := by
    unfold F slot
    rw [norm_smul,lp.norm_single (by norm_num),hu,mul_one,Real.norm_eq_abs,abs_of_pos (hc n)]
  have sum (x) : Summable fun n => F n x := Summable.of_norm_bounded hs fun n => bound n x
  refine ⟨fun x => ∑' n, F n x,continuous_tsum hF hs bound,?_,?_⟩
  · intro x
    have hs' : Summable fun n => ‖F n x‖ := Summable.of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => bound n x) hs
    refine ((norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum (fun n => bound n x) hs)).trans ?_
    unfold c
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  intro x j hj
  change (lp.evalCLM ℝ (fun _ : ℕ => H) 2 j) (∑' n, F n x) = _
  rw [ContinuousLinearMap.map_tsum _ (sum x),tsum_eq_single (j-k)]
  · change c (j-k) • slot (k + (j-k)) (b x) j = _
    rw [Nat.add_sub_of_le hj,slot,lp.single_apply_self]
  intro n hn
  change c n • slot (k+n) (b x) j = _
  rw [slot,lp.single_apply_ne _ _ _ (by omega),smul_zero]

#print axioms polygon
#print axioms tail_map
end HilbertApprox
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
