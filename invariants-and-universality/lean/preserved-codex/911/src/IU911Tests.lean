import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith

/-! The disjoint tests of InvariantChoice.tex, lines 2000–2017. -/
namespace InvariantsUniversality.OrbitCompact
open Set Filter TopologicalSpace Topology
open scoped Classical

universe u v
variable {X : Type u} {Y : Type v}

/-- The separating-fields hypothesis for a single target space. -/
abbrev HasDisjointFields [MeasurableSpace X] (E : X → X → Prop)
    (Y : Type v) [TopologicalSpace Y] [MeasurableSpace Y] : Prop :=
  ∃ P : ℕ → Set (X × Y), (∀ m, MeasurableSet (P m)) ∧
    (∀ m x, (Prod.mk x ⁻¹' P m).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P m)) ∧
    (∀ m x x', E x x' → Prod.mk x ⁻¹' P m = Prod.mk x' ⁻¹' P m) ∧
    ∀ x x', ¬ E x x' → ∃ m, Disjoint (Prod.mk x ⁻¹' P m) (Prod.mk x' ⁻¹' P m)

/-- The printed test with positive index m+1. -/
def tailTest (d : ℕ → Y → Y → ℝ) (u : X → Y) (m : ℕ) : Set (X × Y) :=
  {p | ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1) ∧
    ∀ᶠ n in atTop, d n (u p.1) p.2 ≤ (q : ℝ)}

theorem tailTest_transfer {d : ℕ → Y → Y → ℝ} {u : X → Y}
    (tri : ∀ n a b c, d n a c ≤ d n a b + d n b c)
    {x y : X} (h : Tendsto (fun n => d n (u y) (u x)) atTop (𝓝 0)) (m : ℕ) :
    Prod.mk x ⁻¹' tailTest d u m ⊆ Prod.mk y ⁻¹' tailTest d u m := by
  rintro w ⟨q, pq, hq, hw⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hq
  refine ⟨r, pq.trans hr.le, hr', ?_⟩
  filter_upwards [hw, (tendsto_order.mp h).2 _ (sub_pos.mpr hr)] with n hn hsmall
  change d n (u x) w ≤ (q : ℝ) at hn
  exact (tri n (u y) (u x) w).trans (by linarith)

/-- Closed distance sublevels suffice. This includes sup distance on rows
with the compact product topology, where row distance need not be continuous. -/
theorem tailTest_fields [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    {E : X → X → Prop} {u : X → Y} (mu : Measurable u) (d : ℕ → Y → Y → ℝ)
    (refl : ∀ n a, d n a a = 0) (pos : ∀ n a b, 0 ≤ d n a b)
    (sym : ∀ n a b, d n a b = d n b a)
    (tri : ∀ n a b c, d n a c ≤ d n a b + d n b c)
    (cl : ∀ n q, IsClosed {p : Y × Y | d n p.1 p.2 ≤ q})
    (red : ∀ x y, E x y ↔ Tendsto (fun n => d n (u x) (u y)) atTop (𝓝 0)) :
    HasDisjointFields E Y := by
  let R (m : ℕ) := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)}
  let A (m : ℕ) (q : R m) (N : ℕ) : Set (Y × Y) :=
    ⋂ n ≥ N, {p | d n p.1 p.2 ≤ (q.val : ℝ)}
  have closedA (m : ℕ) (q : R m) (N : ℕ) : IsClosed (A m q N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ => cl n _
  let f (p : X × Y) := (u p.1, p.2)
  have eq (m : ℕ) : tailTest d u m = f ⁻¹' (⋃ q : R m, ⋃ N, A m q N) := by
    ext p
    simp only [tailTest, mem_ofPred_eq, eventually_atTop, mem_preimage, mem_iUnion,
      A, mem_iInter, f]
    constructor
    · rintro ⟨q, p₁, p₂, h⟩
      exact ⟨⟨q, p₁, p₂⟩, h⟩
    · rintro ⟨⟨q, p₁, p₂⟩, h⟩
      exact ⟨q, p₁, p₂, h⟩
  refine ⟨tailTest d u, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [eq]
    exact (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun N =>
      (closedA m q N).measurableSet).preimage ((mu.comp measurable_fst).prodMk measurable_snd)
  · intro m x
    constructor
    · refine ⟨u x, 0, by simp, ?_, Eventually.of_forall fun n => ?_⟩
      · rw [Rat.cast_zero]
        exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
      · simp [refl]
    · rw [eq, ← preimage_comp]
      have co : Continuous (f ∘ Prod.mk x) := by
        exact (continuous_const (y := u x)).prodMk (continuous_id (X := Y))
      simp only [preimage_iUnion]
      exact isSigmaCompact_iUnion _ fun q => isSigmaCompact_iUnion _ fun N =>
        ((closedA m q N).preimage co).isCompact.isSigmaCompact
  · intro m x y hxy
    have h := (red x y).mp hxy
    have h' : Tendsto (fun n => d n (u y) (u x)) atTop (𝓝 0) := by
      simpa only [fun n => sym n (u y) (u x)] using h
    exact Subset.antisymm (tailTest_transfer tri h' m) (tailTest_transfer tri h m)
  · intro x y hxy
    by_contra! h
    apply hxy
    apply (red x y).mpr
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (pos n _ _), ?_⟩
    intro ε he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos he)
    obtain ⟨w, ⟨q, _, hq, hx⟩, ⟨r, _, hr, hy⟩⟩ := Set.not_disjoint_iff.mp (h m)
    filter_upwards [hx, hy] with n hn hn'
    change d n (u x) w ≤ (q : ℝ) at hn
    change d n (u y) w ≤ (r : ℝ) at hn'
    exact (tri n (u x) w (u y)).trans_lt (by rw [sym n w (u y)]; linarith)

abbrev TestCube := ℕ → ℕ → unitInterval

/-- The sup here is on one row. It is deliberately independent of the product metric. -/
noncomputable def rowSup (a b : ℕ → unitInterval) : ℝ := ⨆ i, dist (a i) (b i)

theorem rowSup_bounds (a b : ℕ → unitInterval) (i : ℕ) :
    dist (a i) (b i) ≤ rowSup a b ∧ rowSup a b ≤ 1 := by
  have h (j : ℕ) : dist (a j) (b j) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [(a j).property.1, (a j).property.2, (b j).property.1, (b j).property.2]
  exact ⟨le_ciSup (f := fun j => dist (a j) (b j)) ⟨1, by rintro _ ⟨j, rfl⟩; exact h j⟩ i,
    ciSup_le h⟩

theorem rowSup_le_iff (a b : ℕ → unitInterval) (q : ℝ) :
    rowSup a b ≤ q ↔ ∀ i, |(a i : ℝ) - (b i : ℝ)| ≤ q := by
  simp only [← Real.dist_eq, ← Subtype.dist_eq]
  exact ⟨fun h i => (rowSup_bounds a b i).1.trans h, fun h => ciSup_le h⟩

/-- Expand the witness into the literal rational, tail, and coordinate tests. -/
theorem cube_tailTest_iff (u : X → TestCube) (m : ℕ) (x : X) (w : TestCube) :
    (x, w) ∈ tailTest (fun n a b => rowSup (a n) (b n)) u m ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1) ∧
        ∃ N, ∀ n ≥ N, ∀ i, |(u x n i : ℝ) - (w n i : ℝ)| ≤ (q : ℝ) := by
  simp only [tailTest, mem_ofPred_eq, eventually_atTop, rowSup_le_iff]

/-- The whole compact cube, with asymptotic distance measured by row suprema. -/
theorem cube_separating_fields [MeasurableSpace X] {E : X → X → Prop}
    (u : X → TestCube) (mu : Measurable u)
    (red : ∀ x y, E x y ↔ Tendsto (fun n => rowSup (u x n) (u y n)) atTop (𝓝 0)) :
    HasDisjointFields E TestCube := by
  refine tailTest_fields mu (fun n a b => rowSup (a n) (b n)) ?_ ?_ ?_ ?_ ?_ red
  · intro n a
    simp [rowSup]
  · intro n a b
    exact dist_nonneg.trans (rowSup_bounds (a n) (b n) 0).1
  · intro n a b
    simp only [rowSup, fun i => dist_comm (a n i) (b n i)]
  · intro n a b c
    exact ciSup_le fun i => (dist_triangle (a n i) (b n i) (c n i)).trans
      (add_le_add (rowSup_bounds (a n) (b n) i).1 (rowSup_bounds (b n) (c n) i).1)
  · intro n q
    simp only [rowSup_le_iff, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have c : Continuous (fun a : TestCube => (a n i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply n))
    exact isClosed_le ((c.comp continuous_fst).sub (c.comp continuous_snd)).abs continuous_const

open Metric.PiNatEmbed

/-- Dense distance coordinates recover the exact distance truncated at one. -/
theorem rowSup_dense {M : Type v} [MetricSpace M] [SeparableSpace M] (x y : M) :
    rowSup (fun i => distDenseSeq M i x) (fun i => distDenseSeq M i y) = min 1 (dist x y) := by
  let : Nonempty M := ⟨x⟩
  let f (a z : M) := min 1 (dist a z)
  let D := rowSup (fun i => distDenseSeq M i x) (fun i => distDenseSeq M i y)
  have hd (a : M) (i : ℕ) : (distDenseSeq M i a : ℝ) = f a (denseSeq M i) := by
    simp only [distDenseSeq, coe_projIcc, f, max_eq_right (le_min zero_le_one dist_nonneg)]
  apply le_antisymm
  · refine le_min (rowSup_bounds _ _ 0).2 ?_
    apply ciSup_le
    intro i
    rw [Subtype.dist_eq, Real.dist_eq, hd, hd]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    exact max_le (by simpa only [sub_self, abs_zero] using (dist_nonneg : 0 ≤ dist x y))
      (abs_dist_sub_le _ _ _)
  · have cf (a : M) : Continuous (f a) := continuous_const.min (continuous_const.dist continuous_id)
    have h : |f x y - f y y| ≤ D := by
      apply (denseRange_denseSeq M).induction_on (p := fun z => |f x z - f y z| ≤ D) y
      · exact isClosed_le ((cf x).sub (cf y)).abs continuous_const
      intro i
      rw [← hd, ← hd, ← Real.dist_eq]
      exact (rowSup_bounds (fun j => distDenseSeq M j x) (fun j => distDenseSeq M j y) i).1
    simpa only [f, dist_self, min_eq_right zero_le_one, sub_zero,
      abs_of_nonneg (le_min zero_le_one dist_nonneg)] using h

theorem truncated_zero_iff {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) :
    Tendsto (fun n => min 1 (d n)) atTop (𝓝 0) ↔ Tendsto d atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hd n), ?_⟩
    intro ε he
    filter_upwards [(tendsto_order.mp h).2 _ (lt_min zero_lt_one he)] with n hn
    exact (min_lt_iff.mp hn).resolve_left (not_lt_of_ge (min_le_left _ _)) |>.trans_le
      (min_le_right _ _)
  · intro h
    simpa only [min_eq_right zero_le_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).min h)

/-- Directly below asymptotic equality for a sequence of separable metric spaces.
The distance code can be formed even when X or some of the factors are empty. -/
theorem asymptotic_separating_fields [MeasurableSpace X] {E : X → X → Prop}
    {M : ℕ → Type v} [∀ n, MetricSpace (M n)] [∀ n, SeparableSpace (M n)]
    [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
    (θ : ∀ n, X → M n) (mθ : ∀ n, Measurable (θ n))
    (red : ∀ x y, E x y ↔ Tendsto (fun n => dist (θ n x) (θ n y)) atTop (𝓝 0)) :
    HasDisjointFields E TestCube := by
  let u (x : X) (n i : ℕ) := distDenseSeq (M n) i (θ n x)
  have mu : Measurable u := Measurable.of_eval fun n => Measurable.of_eval fun i =>
    (continuous_distDenseSeq i).measurable.comp (mθ n)
  apply cube_separating_fields u mu
  intro x y
  simp only [red, u, rowSup_dense]
  exact (truncated_zero_iff (d := fun n => dist (θ n x) (θ n y)) fun _ => dist_nonneg).symm

/-- Equality modulo c₀ on real sequences, pulled back by a Borel reduction. -/
theorem c0_separating_fields [MeasurableSpace X] {E : X → X → Prop}
    (θ : X → ℕ → ℝ) (mθ : Measurable θ)
    (red : ∀ x y, E x y ↔ Tendsto (fun n => θ x n - θ y n) atTop (𝓝 0)) :
    HasDisjointFields E TestCube := by
  apply asymptotic_separating_fields (M := fun _ => ℝ) (fun n x => θ x n)
    (measurable_pi_iff.mp mθ)
  intro x y
  simp only [red, Real.dist_eq]
  exact tendsto_zero_iff_abs_tendsto_zero _

/-- For finite metric factors one can use the product itself as the compact target. -/
theorem finite_separating_fields [MeasurableSpace X] {E : X → X → Prop}
    {M : ℕ → Type v} [∀ n, MetricSpace (M n)] [∀ n, Finite (M n)]
    [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
    (θ : ∀ n, X → M n) (mθ : ∀ n, Measurable (θ n))
    (red : ∀ x y, E x y ↔ Tendsto (fun n => dist (θ n x) (θ n y)) atTop (𝓝 0)) :
    HasDisjointFields E (∀ n, M n) := by
  let u (x : X) (n : ℕ) := θ n x
  have mu : Measurable u := Measurable.of_eval mθ
  refine tailTest_fields mu (fun n a b => dist (a n) (b n))
    (fun _ _ => dist_self _) (fun _ _ _ => dist_nonneg) (fun _ _ _ => dist_comm _ _)
    (fun _ _ _ _ => dist_triangle _ _ _) ?_ red
  intro n q
  exact isClosed_le (((continuous_apply n).comp continuous_fst).dist
    ((continuous_apply n).comp continuous_snd)) continuous_const

end InvariantsUniversality.OrbitCompact
