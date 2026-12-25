module
public import IU1183ProductProperties
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Cardinal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 750000
universe u v
variable {D : Type u} {Y : Type v} [MetricSpace D] [MetricSpace Y]

/-- Separate two disjoint closed sets by two values of an absolute extensor. -/
theorem MetricExtensor.separate (hY : MetricExtensor.{u} Y) (a b : Y)
    {A B : Set D} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ f : D → Y, Continuous f ∧ (∀ x ∈ A, f x = a) ∧ (∀ x ∈ B, f x = b) := by
  let g := fun x => if x ∈ A then a else b
  have ha : EqOn g (fun _ => a) A := fun _ hx => ite_eq_left hx
  have hb : EqOn g (fun _ => b) B := fun _ hx =>
    ite_eq_right (fun hx' => disjoint_left.mp hd hx' hx)
  have hg := (continuousOn_const.congr ha).union_of_isClosed (continuousOn_const.congr hb) hA hB
  obtain ⟨f,hf,he⟩ := hY (hA.union hB) _ (continuousOn_iff_continuous_domRestrict.mp hg)
  exact ⟨f,hf,fun x h => (he ⟨x,Or.inl h⟩).trans (ha h),
    fun x h => (he ⟨x,Or.inr h⟩).trans (hb h)⟩

private theorem active_index (ρ : PartitionOfUnity ℕ D univ) (x : D) :
    ∃ n : ℕ, x ∈ tsupport (ρ n) ∧ (n : ℝ) ≤ ∑ᶠ i, ρ i x • (i : ℝ) := by
  obtain ⟨k,hk⟩ := ρ.exists_pos (mem_univ x)
  have hn : (ρ.finsupport x).Nonempty := ⟨k,(ρ.mem_finsupport x).mpr
    (mem_support.mpr hk.ne')⟩
  let n := (ρ.finsupport x).min' hn
  refine ⟨n,subset_closure (mem_support.mpr ((ρ.mem_finsupport x).mp
    (Finset.min'_mem _ hn))),?_⟩
  calc
    (n : ℝ) = ∑ i ∈ ρ.finsupport x, ρ i x * (n : ℝ) := by
      rw [← Finset.sum_mul,ρ.sum_finsupport (mem_univ x),one_mul]
    _ ≤ ∑ i ∈ ρ.finsupport x, ρ i x • (i : ℝ) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i x)
      exact Nat.cast_le.mpr (Finset.min'_le _ _ hi)
    _ = _ := ρ.sum_finsupport_smul_eq_finsum (fun i _ => (i : ℝ))

/-- A sequence on which the real coordinate stays bounded and the marker
coordinates converge must eventually lie in a single member of the cover. -/
theorem detect_patch (hY : MetricExtensor.{u} Y) {a b : Y} (hab : a ≠ b)
    (S : ℕ → Set D) (hc : (⋃ n, interior (S n)) = univ) :
    ∃ B : D → ℝ, Continuous B ∧ ∃ p : ℕ → D → Y, (∀ n, Continuous (p n)) ∧
    ∀ u : ℕ → D, (∃ R, ∀ᶠ m in atTop, B (u m) ≤ R) →
      (∀ n, ∃ y, Tendsto (p n ∘ u) atTop (𝓝 y)) → ∃ n, ∀ᶠ m in atTop, u m ∈ S n := by
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun n => interior (S n)) (fun _ => isOpen_interior) hc.ge
  let B := fun x => ∑ᶠ i, ρ i x • (i : ℝ)
  have hB : Continuous B := ρ.continuous_finsum_smul (g := fun i _ => (i : ℝ))
    (fun _ _ _ => continuousAt_const)
  choose p hp hpa hpb using fun n => MetricExtensor.separate hY a b (isClosed_tsupport (ρ n))
    (isOpen_interior (s := S n)).isClosed_compl (disjoint_compl_right.mono_left (hρ n))
  refine ⟨B,hB,p,hp,?_⟩
  rintro u ⟨R,hR⟩ hu
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have he : ∀ᶠ m in atTop, ∃ n ∈ Finset.range k, p n (u m) = a := by
    filter_upwards [hR] with m hm
    obtain ⟨n,hn,hnb⟩ := active_index ρ (u m)
    exact ⟨n,Finset.mem_range.mpr (Nat.cast_lt.mp ((hnb.trans hm).trans_lt hk)),hpa n _ hn⟩
  obtain ⟨n,_,hna⟩ := (Finset.range k).frequently_exists.mp he.frequently
  obtain ⟨y,hy⟩ := hu n
  have hya : y = a := isClosed_singleton.mem_of_frequently_of_tendsto hna hy
  refine ⟨n,?_⟩
  filter_upwards [hy.eventually_ne (hya ▸ hab : y ≠ b)] with m hm
  exact interior_subset (Classical.byContradiction fun h => hm (hpb n _ h))

#print axioms detect_patch
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
