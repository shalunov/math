module
public import IU1183ProductProperties
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Linarith
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open Set Function Topology TopologicalSpace Filter
set_option maxHeartbeats 600000

/-- Noncompactness in a metric space yields a sequence eventually outside
a suitable neighborhood of each point. -/
private theorem escaping_sequence (Y : Type*) [MetricSpace Y] (hn : ¬ CompactSpace Y) :
    ∃ y : ℕ → Y, ∀ z : Y, ∃ V ∈ 𝓝 z, ∃ N : ℕ, ∀ n ≥ N, y n ∉ V := by
  classical
  have hy : ∃ y : ℕ → Y, ∀ z : Y, ¬ MapClusterPt z atTop y := by
    by_contra! h
    apply hn
    refine compactSpace_iff_seqCompactSpace.mpr ⟨?_⟩
    intro y _
    obtain ⟨z,hz⟩ := h y
    exact ⟨z,mem_univ z,hz.tendsto_subseq⟩
  obtain ⟨y,hy⟩ := hy
  refine ⟨y,?_⟩
  intro z
  by_contra! h
  apply hy z
  rw [mapClusterPt_iff_frequently]
  exact fun V hv => frequently_atTop.mpr (h V hv)

/-- Extend a sequence constantly on alternating unit intervals. The gaps
are filled by the metric extension property. -/
private theorem alternate_intervals {Y : Type*} [TopologicalSpace Y]
    (h : MetricExtensor.{0} Y) (y : ℕ → Y) :
    ∃ g : ℝ → Y, Continuous g ∧ ∀ (n : ℕ) (t : ℝ), 2*n ≤ t → t ≤ 2*n+1 → g t = y n := by
  classical
  let F (n : ℕ) := Icc (2*n : ℝ) (2*n+1)
  have hF : LocallyFinite F := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt (x+1)
    refine ⟨Iio (x+1),Iio_mem_nhds (by linarith),(finite_Iic N).subset ?_⟩
    rintro n ⟨t,ht,ht'⟩
    have hl : (2:ℝ)*n ≤ t := ht.1
    have hu : t < x+1 := ht'
    change n ≤ N
    have hd : (n : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hd
  have hc (n) : IsClosed (F n) := isClosed_Icc
  have he {i j : ℕ} {x : ℝ} (hi : x ∈ F i) (hj : x ∈ F j) : i = j := by
    have hle {n m : ℕ} (hn : x ∈ F n) (hm : x ∈ F m) : n ≤ m := by
      by_contra! hnm
      have hm' : (m:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hnm
      change (2:ℝ)*n ≤ x ∧ _ at hn
      change _ ∧ x ≤ (2:ℝ)*m+1 at hm
      linarith [hn.1,hm.2]
    exact le_antisymm (hle hi hj) (hle hj hi)
  let A := ⋃ n, F n
  let k (x : A) := (mem_iUnion.mp x.2).choose
  have hk (x : A) : x.val ∈ F (k x) := (mem_iUnion.mp x.2).choose_spec
  have hf : Continuous (fun x : A => y (k x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := y (k x))).congr
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (hF.eventually_subset hc x.val)] with z hz
    exact congrArg y (he (hk x) (hz (hk z)))
  obtain ⟨g,hg,e⟩ := h (hF.isClosed_iUnion hc) _ hf
  refine ⟨g,hg,?_⟩
  intro n t ht hu
  have ht' : t ∈ F n := ⟨ht,hu⟩
  let x : A := ⟨t,mem_iUnion.mpr ⟨n,ht'⟩⟩
  exact (e x).trans (congrArg y (he (hk x) ht'))

/-- In a pair of copies of the space, one coordinate always lies in a
prescribed late term of the escaping sequence when the parameter is large.
The construction uses no completeness assumption on the metric. -/
theorem escape_pair (Y : Type*) [MetricSpace Y] (h : MetricExtensor.{0} Y)
    (hn : ¬ CompactSpace Y) :
    ∃ γ : ℝ → Y × Y, Continuous γ ∧ ∀ (u : ℕ → ℝ) (z : Y × Y),
      Tendsto (γ ∘ u) atTop (𝓝 z) → ∃ R : ℝ, ∀ᶠ n in atTop, u n ≤ R := by
  obtain ⟨y,hy⟩ := escaping_sequence Y hn
  obtain ⟨g,hg,e⟩ := alternate_intervals h y
  let γ (t : ℝ) := (g t, g (t+1))
  refine ⟨γ,hg.prodMk (hg.comp (continuous_id.add continuous_const)),?_⟩
  intro u z hz
  obtain ⟨V,hV,N,hN⟩ := hy z.1
  obtain ⟨W,hW,M,hM⟩ := hy z.2
  refine ⟨2 * (N + (M:ℝ)),?_⟩
  rw [nhds_prod_eq] at hz
  filter_upwards [hz.fst.eventually (eventually_mem_set.mpr hV),
    hz.snd.eventually (eventually_mem_set.mpr hW)] with k h1 h2
  by_contra! ht
  let n := ⌊u k / 2⌋₊
  have hnm : N + M ≤ n := Nat.le_floor (by rw [Nat.cast_add]; linarith)
  have hn : N ≤ n := (Nat.le_add_right N M).trans hnm
  have hm : M ≤ n := (Nat.le_add_left M N).trans hnm
  have hlo : (n:ℝ) ≤ u k / 2 := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) M])
  have hhi : u k / 2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases he : u k ≤ 2*(n:ℝ)+1
  · apply hN n hn
    rw [← e n (u k) (by linarith) he]
    exact h1
  · apply hM (n+1) (Nat.le_succ_of_le hm)
    rw [← e (n+1) (u k + 1) (by rw [Nat.cast_add,Nat.cast_one]; linarith)
      (by rw [Nat.cast_add,Nat.cast_one]; linarith)]
    exact h2

#print axioms escape_pair
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
