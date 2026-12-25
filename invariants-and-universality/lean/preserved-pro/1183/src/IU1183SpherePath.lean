module
public import IU1183SphereGauge
import Mathlib.Topology.Algebra.Order.Archimedean
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

def amp (n : ℕ) (t : ℝ) : ℝ := max ((n + 1 : ℝ) - (n + 1 : ℝ)^2 * t) 0

theorem amp_zero {n : ℕ} {t : ℝ} (ht : 1 ≤ (n + 1 : ℝ) * t) : amp n t = 0 := by
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ (n+1:ℝ) by positivity)
  exact max_eq_right (by nlinarith)

def path (t : ℝ) : ℓ²(I,ℝ) :=
  ∑ᶠ n : ℕ, lp.single 2 (e n) (amp n t)

theorem path_sum {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ (N:ℝ) * t) :
    path e t = ∑ n ∈ Finset.range N, lp.single 2 (e n) (amp n t) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra h
  have hle : (N:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (le_of_not_gt (fun h' => h (Finset.mem_range.mpr h')))
  have hh : 1 ≤ (n+1:ℝ)*t := hN.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  exact hn (by simp only [amp_zero hh,lp.single_zero])

theorem path_cut {t : ℝ} (ht : 1 ≤ t) : path e t = 0 := by
  have h (n : ℕ) : amp n t = 0 :=
    amp_zero (ht.trans (le_mul_of_one_le_left (by linarith) (by simp)))
  simp [path,h]

theorem path_cont {t : ℝ} (ht : 0 < t) : ContinuousAt (path e) t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / t)
  have hN' := (div_lt_iff₀ ht).mp hN
  let g (s : ℝ) : ℓ²(I,ℝ) := ∑ n ∈ Finset.range N, lp.single 2 (e n) (amp n s)
  have hg : Continuous g := by
    apply continuous_finsetSum
    intro n _
    exact (lp.isometry_single (p := 2) (E := fun _ : I => ℝ) (e n)).continuous.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
  apply hg.continuousAt.congr
  filter_upwards [lt_mem_nhds ht, (continuous_const.mul continuous_id).continuousAt
    (lt_mem_nhds hN')] with s hs hns
  exact (path_sum e hs (N := N) (le_of_lt hns)).symm

theorem path_eval {t : ℝ} (ht : 0 < t) (n : ℕ) : path e t (e n) = amp n t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (n:ℝ) (1 / t))
  have hn := Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hN)
  rw [path_sum e ht ((div_lt_iff₀ ht).mp (lt_of_le_of_lt (le_max_right _ _) hN)).le,
    lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · exact lp.single_apply_self _ _ _
  · intro m _ h
    exact lp.single_apply_ne _ _ _ (e.injective.ne h.symm)

theorem path_off {t : ℝ} (ht : 0 < t) {i : I} (hi : ¬∃ n, e n = i) :
    path e t i = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / t)
  rw [path_sum e ht ((div_lt_iff₀ ht).mp hN).le,lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun n _ => lp.single_apply_ne _ _ _ (fun h => hi ⟨n,h.symm⟩)

theorem path_bound (y : ℓ²(I,ℝ)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    gauge e (y + path e s) ≤ gauge e (y + path e t) + |s - t|/2 := by
  apply gauge_le_add e (by positivity)
  intro i
  rw [lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  by_cases hi : ∃ n, e n = i
  · obtain ⟨n,rfl⟩ := hi
    rw [path_eval e hs,path_eval e ht,wt,length_nat,div_le_iff₀ (by positivity)]
    unfold amp
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm t s]
    exact le_of_eq (by ring)
  · rw [path_off e hs hi,path_off e ht hi,sub_zero,abs_zero,zero_div]
    positivity

#print axioms path_cont
#print axioms path_bound
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
