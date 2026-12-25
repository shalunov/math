module
public import IU1183HilbertBlocks
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

/-- A local scale small enough for the prescribed control. Its value can
be compared at the two ends of any allowed displacement. -/
theorem scale {P : Type*} [MetricSpace P] (R : Set (P × P)) (hr : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ a : P → ℝ, Continuous a ∧ (∀ y, 0 < a y) ∧
      ∀ y z, dist y z ≤ 3 * a y → (y,z) ∈ R ∧ a z ≤ 2 * a y := by
  let S := (interior R)ᶜ
  by_cases hn : S.Nonempty
  · let b (y : P) := infDist (y,y) S
    have cb : Continuous b := (continuous_infDist_pt S).comp (continuous_id.prodMk continuous_id)
    have hb (y) : 0 < b y :=
      (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hn).mp
        (fun h => h (mem_interior_iff_mem_nhds.mpr (hr y)))
    refine ⟨fun y => b y / 4, cb.div_const _,fun y => by have := hb y; positivity,?_⟩
    intro y z h
    have h' : dist y z < b y := by linarith [hb y]
    constructor
    · by_contra he
      have hm : (y,z) ∈ S := fun h => he (interior_subset h)
      have hd : b y ≤ dist (y,y) (y,z) := infDist_le_dist_of_mem hm
      rw [dist_prod_same_left] at hd
      exact h'.not_ge hd
    have hu : b z ≤ b y + dist (z,z) (y,y) := infDist_le_infDist_add_dist
    rw [Prod.dist_eq,max_self,dist_comm] at hu
    linarith
  refine ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one,fun y z _ => ⟨?_,by norm_num⟩⟩
  exact interior_subset (Classical.byContradiction fun h => hn ⟨(y,z),h⟩)

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

def slot (n : ℕ) (v : H) : Blocks H := lp.single 2 n v

omit [NormedSpace ℝ H] in
theorem slot_iso (n : ℕ) : Isometry (slot (H := H) n) :=
  lp.isometry_single (E := fun _ : ℕ => H) (p := 2) n

theorem eval_cont (n : ℕ) : Continuous (fun y : Blocks H => y n) :=
  (lp.evalCLM ℝ (fun _ : ℕ => H) 2 n).continuous

def trimH (n : ℕ) (y : Blocks H) : Blocks H := ∑ j ∈ Finset.range n, slot j (y j)

theorem trimH_cont (n : ℕ) : Continuous (trimH (H := H) n) :=
  continuous_finsetSum _ fun j _ => (slot_iso j).continuous.comp (eval_cont j)

omit [NormedSpace ℝ H] in
theorem trimH_apply (n : ℕ) (y : Blocks H) (j : ℕ) :
    trimH n y j = if j < n then y j else 0 := by
  unfold trimH slot
  rw [lp.coeFn_sum,Finset.sum_apply]
  by_cases hj : j < n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj),lp.single_apply_self,ite_eq_left hj]
    exact fun k _ hk => lp.single_apply_ne _ _ _ (Ne.symm hk)
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk => lp.single_apply_ne _ _ _
      (fun h => hj (h.symm ▸ Finset.mem_range.mp hk))

omit [NormedSpace ℝ H] in
theorem trimH_limit (y : Blocks H) : Tendsto (fun n => trimH n y) atTop (𝓝 y) :=
  (lp.hasSum_single ENNReal.ofNat_ne_top y).tendsto_sum_nat

omit [NormedSpace ℝ H] in
private theorem trimH_mono (y : Blocks H) {n m : ℕ} (hn : n ≤ m) :
    dist y (trimH m y) ≤ dist y (trimH n y) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply lp.norm_mono (by norm_num)
  intro j
  change ‖y j - trimH m y j‖ ≤ ‖y j - trimH n y j‖
  rw [trimH_apply,trimH_apply]
  by_cases h : j < m
  · rw [ite_eq_left h,sub_self,norm_zero]
    exact norm_nonneg _
  rw [ite_eq_right h,ite_eq_right (fun h' => h (h'.trans_le hn))]

/-- Averaging admissible integer cutoffs gives a continuous real cutoff.
Both adjacent integer cutoffs retain enough coordinates. -/
theorem cutoff (a : Blocks H → ℝ) (ca : Continuous a) (pa : ∀ y, 0 < a y) :
    ∃ t : Blocks H → ℝ, Continuous t ∧ (∀ y, 0 ≤ t y) ∧
      ∀ y n, t y < (n:ℕ) + (1:ℝ) → dist y (trimH n y) < a y := by
  let U (n : ℕ) := {y : Blocks H | dist y (trimH n y) < a y}
  have hu (n) : IsOpen (U n) := isOpen_lt (continuous_id.dist (trimH_cont n)) ca
  have hc : univ ⊆ ⋃ n, U n := by
    intro y _
    obtain ⟨n,hn⟩ := ((trimH_limit y).eventually (ball_mem_nhds _ (pa y))).exists
    exact mem_iUnion.mpr ⟨n,mem_ball'.mp hn⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hu hc
  let φ (i : ℕ) (_ : Blocks H) := (i:ℝ)
  let t (y : Blocks H) := ∑ᶠ i, ρ i y • φ i y
  have ct : Continuous t := ρ.continuous_finsum_smul (g := φ) (fun _ _ _ => continuousAt_const)
  have eq (y) : t y = ∑ i ∈ ρ.finsupport y, ρ i y * (i:ℝ) :=
    (ρ.sum_finsupport_smul_eq_finsum (x₀ := y) φ).symm
  refine ⟨t,ct,fun y => (eq y).symm ▸ ?_,?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i y) (Nat.cast_nonneg i)
  intro y n hn
  by_contra h
  apply hn.not_ge
  calc
    (n:ℝ) + 1 = ∑ i ∈ ρ.finsupport y, ρ i y * ((n:ℝ) + 1) := by
      rw [← Finset.sum_mul,ρ.sum_finsupport (mem_univ y),one_mul]
    _ ≤ t y := by
      rw [eq]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i y)
      have hmem : y ∈ U i := hρ i (subset_closure ((ρ.mem_finsupport y).mp hi))
      have hi' : n < i :=
        lt_of_not_ge fun hin => h (lt_of_le_of_lt (trimH_mono y hin) hmem)
      exact_mod_cast (Nat.succ_le_iff.mpr hi')

#print axioms scale
#print axioms cutoff
end HilbertApprox
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
