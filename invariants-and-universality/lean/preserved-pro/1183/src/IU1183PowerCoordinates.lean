module
public import IU1183ProductProperties
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
@[expose] public section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Power
universe v u
set_option maxHeartbeats 600000
variable {Y : Type u} [TopologicalSpace Y]

/-- Every neighborhood contains a smaller one on which a finite prefix
suffices for membership in the original neighborhood. -/
theorem cylinder_nhds {U : Set (ℕ → Y)} {y : ℕ → Y} (hU : IsOpen U) (hy : y ∈ U) :
    ∃ N : ℕ, ∃ V : Set (ℕ → Y), IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∀ z ∈ V, ∀ w : ℕ → Y, (∀ i < N, w i = z i) → w ∈ U := by
  obtain ⟨F,T,hT,sub⟩ := isOpen_pi_iff.mp hU y hy
  refine ⟨F.sup id + 1,(F : Set ℕ).pi T,
    isOpen_set_pi F.finite_toSet (fun i hi => (hT i hi).1),
    fun i hi => (hT i hi).2,sub,?_⟩
  intro z hz w hw
  apply sub
  intro i hi
  rw [hw i (Nat.lt_succ_of_le (Finset.le_sup (f := id) (show i ∈ F from hi)))]
  exact hz i hi

/-- Open neighborhoods on which preserving the first n entries guarantees
the prescribed closeness relation. -/
theorem prefix_cover (R : Set ((ℕ → Y) × (ℕ → Y))) (hr : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ U : ℕ → Set (ℕ → Y), (∀ n, IsOpen (U n)) ∧ (∀ y, ∃ n, y ∈ U n) ∧
      ∀ n, ∀ y ∈ U n, ∀ z, (∀ i < n, z i = y i) → (y,z) ∈ R := by
  let S (n : ℕ) := {y : ℕ → Y | ∀ z : ℕ → Y, (∀ i < n, z i = y i) → (y,z) ∈ R}
  refine ⟨fun n => interior (S n),fun _ => isOpen_interior,?_,fun _ _ hy => interior_subset hy⟩
  intro y
  obtain ⟨U,hU,hy,hsub⟩ := exists_nhds_square (hr y)
  obtain ⟨N,V,hV,hv,hvu,h⟩ := cylinder_nhds hU hy
  exact ⟨N,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (hV.mem_nhds hv) (fun z hz w hw => hsub ⟨hvu hz,h z hz w hw⟩))⟩

/-- A continuous family of thresholds on a countable open cover. A point
passes level two eventually. Once it passes level one at index n it passes
level two at every index at least 2n. -/
theorem thresholds {P : Type u} [MetricSpace P] {U : ℕ → Set P}
    (ho : ∀ n, IsOpen (U n)) (hc : ∀ y, ∃ n, y ∈ U n) :
    ∃ t : ℕ → P → ℝ, (∀ n, Continuous (t n)) ∧
      (∀ y, ∃ n, 2 < t n y) ∧
      (∀ n y, 1 < t n y → ∃ i ≤ n, y ∈ U i) ∧
      ∀ n m y, 2*n ≤ m → 1 < t n y → 2 ≤ t m y := by
  classical
  have he (i : ℕ) : ∃ f : P → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ y, (0 < f y ↔ y ∈ U i) := by
    by_cases h : (U i)ᶜ.Nonempty
    · refine ⟨fun y => Metric.infDist y (U i)ᶜ,Metric.continuous_infDist_pt _,
        fun _ => Metric.infDist_nonneg,fun y => ?_⟩
      rw [← (ho i).isClosed_compl.notMem_iff_infDist_pos h,mem_compl_iff,not_not]
    · exact ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,
        fun y => ⟨fun _ => Classical.byContradiction fun hy => h ⟨y,hy⟩,fun _ => zero_lt_one⟩⟩
  choose f hf hn hp using he
  let A (n : ℕ) (y : P) := ∑ i ∈ Finset.range (n+1), f i y
  have mono (n m : ℕ) (h : n ≤ m) (y : P) : A n y ≤ A m y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
      (fun i _ _ => hn i y)
  let t (n : ℕ) (y : P) := (n : ℝ) * A n y
  refine ⟨t,fun n => continuous_const.mul
    (continuous_finsetSum (Finset.range (n+1)) fun i _ => hf i),?_,?_,?_⟩
  · intro y
    obtain ⟨i,hi⟩ := hc y
    have hfi := (hp i y).mpr hi
    obtain ⟨j,hj⟩ := exists_nat_gt (2 / f i y)
    let n := max i j
    have hni : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
    have hA : f i y ≤ A n y := Finset.single_le_sum (fun k _ => hn k y) hni
    have hnj : (j : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _)
    exact ⟨n,((div_lt_iff₀ hfi).mp (hj.trans_le hnj)).trans_le
      (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _))⟩
  · intro n y hy
    by_contra! h
    have hz : A n y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact le_antisymm (le_of_not_gt (fun h' =>
        h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ((hp i y).mp h'))) (hn i y)
    rw [show t n y = (n : ℝ) * A n y from rfl,hz,mul_zero] at hy
    exact absurd hy (by norm_num)
  · intro n m y h hy
    have hn' : 0 ≤ A n y := Finset.sum_nonneg fun i _ => hn i y
    have h' : (2:ℝ) * n ≤ m := by exact_mod_cast h
    calc
      (2:ℝ) ≤ 2 * t n y := by linarith only [hy]
      _ = (2 * n) * A n y := (mul_assoc _ _ _).symm
      _ ≤ t m y := mul_le_mul h' (mono n m (by omega) y) hn' (Nat.cast_nonneg _)

/-- Local recovery of every coordinate of a known closed embedding
suffices for a continuous map to be a closed embedding. -/
theorem of_local_decoder {D : Type v} [TopologicalSpace D] {P : Type u}
    [TopologicalSpace P] [MetrizableSpace P] {g e : D → P} (hg : Continuous g)
    (he : IsClosedEmbedding e)
    (hd : ∀ y : P, ∃ q : P → P, Continuous q ∧
      ∃ U ∈ 𝓝 y, ∀ x, g x ∈ U → q (g x) = e x) : IsClosedEmbedding g := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hg ?_ ?_
  · intro x z h
    obtain ⟨q,_,U,hU,hq⟩ := hd (g x)
    have hx := mem_of_mem_nhds hU
    apply he.injective
    rw [← hq x hx,← hq z (h ▸ hx),h]
  · intro A hA
    apply IsSeqClosed.isClosed
    intro u y hu hy
    choose x hx hxu using hu
    have hgu : Tendsto (g ∘ x) atTop (𝓝 y) := by rw [show g ∘ x = u from funext hxu]; exact hy
    obtain ⟨q,hq,U,hU,h⟩ := hd y
    have hl : Tendsto (e ∘ x) atTop (𝓝 (q y)) := by
      refine ((hq.tendsto y).comp hgu).congr' ?_
      filter_upwards [hgu.eventually hU] with n hn
      exact h (x n) hn
    have ha : q y ∈ e '' A :=
      (he.isClosedMap A hA).mem_of_tendsto hl (Eventually.of_forall fun i => ⟨x i,hx i,rfl⟩)
    obtain ⟨z,hz,heq⟩ := ha
    rw [← heq] at hl
    exact ⟨z,hz,tendsto_nhds_unique ((hg.tendsto z).comp (he.tendsto_nhds_iff.mpr hl)) hgu⟩

#print axioms cylinder_nhds
#print axioms prefix_cover
#print axioms thresholds
#print axioms of_local_decoder
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Power
end
