module
public import IU1183HilbertDensity
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal ENNReal lp Classical RealInnerProductSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1000000
universe u
variable {Y : Type u} [MetricSpace Y]

/-- A system of maps to the unit sphere. Vectors at different scales
are orthogonal, as are vectors for points sufficiently far apart. -/
theorem hilbert_scales {D : Set Y} (hd : Dense D) :
    ∃ v : ℕ → Y → ℓ²(ℕ × D, ℝ), (∀ n, Continuous (v n)) ∧
      (∀ n y, ‖v n y‖ = 1) ∧
      ∀ (m n : ℕ) (x y : Y), (m ≠ n ∨ 1 / ((m : ℝ) + 1) ≤ dist x y) →
        ⟪v m x,v n y⟫ = 0 := by
  let E := ℓ²(ℕ × D, ℝ)
  let r (k : ℕ) := 1 / ((k:ℝ)+1) / 2
  let U (k : ℕ) (i : D) := ball i.val (r k)
  have hcov (k : ℕ) : univ ⊆ ⋃ i, U k i := by
    intro y _
    obtain ⟨a,ha,hya⟩ := Metric.mem_closure_iff.mp (hd y) (r k) (by unfold r; positivity)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,mem_ball.mpr hya⟩
  choose ρ hρ using fun k => PartitionOfUnity.exists_isSubordinate isClosed_univ (U k)
    (fun _ => isOpen_ball) (hcov k)
  let b (k : ℕ) (i : D) : E := lp.single 2 (k,i) (1:ℝ)
  let f (k : ℕ) (x : Y) : E := ∑ᶠ i, ρ k i x • b k i
  have hf (k : ℕ) : Continuous (f k) :=
    (ρ k).continuous_finsum_smul (g := fun i _ => b k i) fun _ _ _ => continuousAt_const
  have hsum (k : ℕ) (x : Y) : f k x = ∑ i ∈ (ρ k).finsupport x, ρ k i x • b k i :=
    ((ρ k).sum_finsupport_smul_eq_finsum (x₀ := x) (fun i _ => b k i)).symm
  have hbb {k l : ℕ} {i j : D} (h : (k,i) ≠ (l,j)) :
      ⟪b k i,b l j⟫ = 0 := by
    unfold b
    rw [lp.inner_single_left,lp.single_apply_ne _ _ _ h,inner_zero_right]
  have hn (k : ℕ) (x : Y) : f k x ≠ 0 := by
    obtain ⟨i,hi⟩ := (ρ k).exists_pos (mem_univ x)
    have hmi : i ∈ (ρ k).finsupport x := ((ρ k).mem_finsupport x).mpr (mem_support.mpr hi.ne')
    have he : ⟪b k i,f k x⟫ = ρ k i x := by
      rw [hsum,inner_sum,Finset.sum_eq_single_of_mem i hmi,real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      · simp [b,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
      · intro j _ hji
        rw [real_inner_smul_right,hbb (by simp [Ne.symm hji]),mul_zero]
    intro h
    rw [h,inner_zero_right] at he
    exact hi.ne he
  let v (k : ℕ) (x : Y) := ‖f k x‖⁻¹ • f k x
  refine ⟨v,fun k => ((hf k).norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn k x))).smul (hf k),
    fun k x => ?_,?_⟩
  · unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (hn k x))]
  intro m n x y h
  have hh : ⟪f m x,f n y⟫ = 0 := by
    rw [hsum,hsum,sum_inner]
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left,real_inner_smul_right,hbb, mul_zero,mul_zero]
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hx : dist x i.val < r m := mem_ball.mp (hρ m i
      (subset_closure (((ρ m).mem_finsupport x).mp hi)))
    have hy : dist y i.val < r m := mem_ball.mp (hρ m i
      (subset_closure (((ρ m).mem_finsupport y).mp hj)))
    unfold r at hx hy
    linarith [h.resolve_left (not_not.mpr rfl),dist_triangle_right x y i.val]
  unfold v
  rw [real_inner_smul_left,real_inner_smul_right,hh,mul_zero,mul_zero]

#print axioms hilbert_scales
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
