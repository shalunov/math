import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Polish

/-! Coordinate permutations on finite metric spaces with displacements tending
uniformly to zero. To obtain the Polish topology we record each permutation
and the first tail on which all displacements are below each reciprocal scale. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter Topology

noncomputable section

structure CZeroGroup (Z : ℕ → Type) [∀ n, MetricSpace (Z n)] where
  perm : ∀ n, Equiv.Perm (Z n)
  small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z : Z n, dist z (perm n z) < ε

namespace CZeroGroup

variable {Z : ℕ → Type} [∀ n, MetricSpace (Z n)]

private theorem perm_injective :
    Function.Injective (perm (Z := Z)) := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩ e
  change p = q at e
  subst q
  rfl

private theorem small_mul {Y : Type} [MetricSpace Y] {g h : Equiv.Perm Y}
    {ε : ℝ} (hg : ∀ z, dist z (g z) < ε / 2) (hh : ∀ z, dist z (h z) < ε / 2) (z : Y) :
    dist z ((g * h) z) < ε :=
  (dist_triangle _ (h z) _).trans_lt ((add_lt_add (hh z) (hg (h z))).trans_eq (add_halves _))

private theorem small_inv {Y : Type} [MetricSpace Y] {g : Equiv.Perm Y}
    {ε : ℝ} (hg : ∀ z, dist z (g z) < ε) (z : Y) : dist z (g⁻¹ z) < ε := by
  rw [dist_comm, Equiv.Perm.inv_def]
  simpa using hg (g.symm z)

instance : Group (CZeroGroup Z) where
  one := ⟨1, fun ε hε => ⟨0, fun n _ z => by simpa using hε⟩⟩
  mul g h := ⟨g.perm * h.perm, by
    intro ε hε
    obtain ⟨M, hg⟩ := g.small _ (half_pos hε)
    obtain ⟨N, hh⟩ := h.small _ (half_pos hε)
    exact ⟨max M N, fun n hn => small_mul (hg n ((le_max_left _ _).trans hn))
      (hh n ((le_max_right _ _).trans hn))⟩⟩
  inv g := ⟨g.perm⁻¹, by
    intro ε hε
    obtain ⟨M, hg⟩ := g.small ε hε
    exact ⟨M, fun n hn => small_inv (hg n hn)⟩⟩
  one_mul g := perm_injective (one_mul g.perm)
  mul_one g := perm_injective (mul_one g.perm)
  mul_assoc g h k := perm_injective (mul_assoc g.perm h.perm k.perm)
  inv_mul_cancel g := perm_injective (inv_mul_cancel g.perm)

instance : MulAction (CZeroGroup Z) ((n : ℕ) → Z n) where
  smul g x n := g.perm n (x n)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem tendsto_dist (g : CZeroGroup Z) (x : (n : ℕ) → Z n) :
    Tendsto (fun n => dist (x n) ((g • x) n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := g.small ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hN n hn (x n)

private def scale (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem scale_pos (k : ℕ) : 0 < scale k :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

open Classical in
private def cutoff (g : CZeroGroup Z) (k : ℕ) := Nat.find (g.small _ (scale_pos k))

private theorem tail (g : CZeroGroup Z) (k : ℕ) :
    ∀ n ≥ cutoff g k, ∀ z, dist z (g.perm n z) < scale k := by
  classical
  exact Nat.find_spec (g.small _ (scale_pos k))

private theorem cutoff_le (g : CZeroGroup Z) (k N : ℕ)
    (h : ∀ n ≥ N, ∀ z, dist z (g.perm n z) < scale k) : cutoff g k ≤ N := by
  classical
  exact Nat.find_min' (g.small _ (scale_pos k)) h

variable [∀ n, Fintype (Z n)]

private def enc (Y : Type) [Fintype Y] : Equiv.Perm Y → ℕ :=
  (Countable.exists_injective_nat (Equiv.Perm Y)).choose

private theorem enc_inj (Y : Type) [Fintype Y] : Function.Injective (enc Y) :=
  (Countable.exists_injective_nat (Equiv.Perm Y)).choose_spec

private def code (g : CZeroGroup Z) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun n => enc (Z n) (g.perm n)) (cutoff g)

instance : TopologicalSpace (CZeroGroup Z) := TopologicalSpace.induced code inferInstance

private theorem coding : IsEmbedding (code (Z := Z)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro g h e
  exact perm_injective (funext fun n => enc_inj (Z n) (congrFun e (.inl n)))

private theorem discrete_limit {ι : Type*} {l : Filter ι} {Y : Type*}
    [TopologicalSpace Y] [DiscreteTopology Y] {f : ι → Y} {x : Y}
    (h : Tendsto f l (𝓝 x)) : ∀ᶠ i in l, f i = x := by
  rwa [nhds_discrete, tendsto_pure] at h

omit [∀ n, Fintype (Z n)] in
/-- A common bound on a tail, together with agreement up to that tail,
determines the least cutoff. -/
private theorem same_cutoff (g h : CZeroGroup Z) (k N : ℕ)
    (ht : ∀ n ≥ N, ∀ z, dist z (g.perm n z) < scale k)
    (hs : ∀ n ≥ N, ∀ z, dist z (h.perm n z) < scale k)
    (e : ∀ n < N, g.perm n = h.perm n) : cutoff g k = cutoff h k := by
  apply le_antisymm
  · apply cutoff_le
    intro n hn
    rcases lt_or_ge n N with lt | ge
    · rw [e n lt]
      exact tail h k n hn
    · exact ht n ge
  · apply cutoff_le
    intro n hn
    rcases lt_or_ge n N with lt | ge
    · rw [← e n lt]
      exact tail g k n hn
    · exact hs n ge

private theorem convergence {ι : Type*} {l : Filter ι} {f : ι → CZeroGroup Z}
    {g : CZeroGroup Z} :
    Tendsto f l (𝓝 g) ↔
      (∀ n, ∀ᶠ i in l, (f i).perm n = g.perm n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ i in l, ∀ n ≥ N, ∀ z,
        dist z ((f i).perm n z) < ε := by
  rw [coding.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h
    constructor
    · intro n
      filter_upwards [discrete_limit (h (.inl n))] with i hi
      exact enc_inj (Z n) hi
    · intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨cutoff g k, ?_⟩
      filter_upwards [discrete_limit (h (.inr k))] with i hi
      change cutoff (f i) k = cutoff g k at hi
      rw [← hi]
      exact fun n hn z => (tail (f i) k n hn z).trans hk
  · rintro ⟨he, ht⟩ (n | k)
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [he n] with i hi
      exact congrArg (enc (Z n)) hi
    · obtain ⟨N, hN⟩ := ht _ (scale_pos k)
      let M := max N (cutoff g k)
      have hm : ∀ᶠ i in l, ∀ n < M, (f i).perm n = g.perm n :=
        (eventually_all_finite (finite_Iio M)).mpr fun n _ => he n
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hN, hm] with i hi hi'
      exact same_cutoff (f i) g k M
        (fun n hn => hi n ((le_max_left _ _).trans hn))
        (fun n hn => tail g k n ((le_max_right _ _).trans hn)) hi'

private theorem closed_range : IsClosed (range (code (Z := Z))) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp hy
  choose g hg using hu
  have point (i : ℕ ⊕ ℕ) : ∀ᶠ j in atTop, code (g j) i = y i := by
    filter_upwards [discrete_limit (tendsto_pi_nhds.mp lim i)] with j hj
    rw [hg j]
    exact hj
  have rep (n : ℕ) : ∃ p : Equiv.Perm (Z n), enc (Z n) p = y (.inl n) := by
    obtain ⟨j, hj⟩ := (point (.inl n)).exists
    exact ⟨(g j).perm n, hj⟩
  choose p hp using rep
  have agree (n : ℕ) : ∀ᶠ j in atTop, (g j).perm n = p n := by
    filter_upwards [point (.inl n)] with j hj
    exact enc_inj (Z n) (hj.trans (hp n).symm)
  have bound (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ᶠ j in atTop, ∀ n ≥ N, ∀ z, dist z ((g j).perm n z) < ε := by
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    refine ⟨y (.inr k), ?_⟩
    filter_upwards [point (.inr k)] with j hj
    change cutoff (g j) k = y (.inr k) at hj
    rw [← hj]
    exact fun n hn z => (tail (g j) k n hn z).trans hk
  have smallp (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ z, dist z (p n z) < ε := by
    obtain ⟨N,hN⟩ := bound ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j,hj,hj'⟩ := (hN.and (agree n)).exists
    rw [← hj']
    exact hj n hn
  let a : CZeroGroup Z := ⟨p, smallp⟩
  have ha : Tendsto g atTop (𝓝 a) := convergence.mpr ⟨agree, bound⟩
  exact ⟨a, tendsto_nhds_unique (coding.isInducing.tendsto_nhds_iff.mp ha)
    (lim.congr' (Eventually.of_forall fun j => (hg j).symm))⟩

instance : PolishSpace (CZeroGroup Z) :=
  (IsClosedEmbedding.mk coding closed_range).polishSpace

instance : MeasurableSpace (CZeroGroup Z) := borel _

instance : BorelSpace (CZeroGroup Z) := ⟨rfl⟩

instance : IsTopologicalGroup (CZeroGroup Z) where
  continuous_mul := by
    refine continuous_iff_continuousAt.mpr fun p => convergence.mpr ?_
    obtain ⟨e1,t1⟩ := convergence.mp (continuousAt_fst (p := p))
    obtain ⟨e2,t2⟩ := convergence.mp (continuousAt_snd (p := p))
    constructor
    · intro n
      filter_upwards [e1 n, e2 n] with i hi hi'
      exact congrArg₂ (· * ·) hi hi'
    · intro ε hε
      obtain ⟨M,hM⟩ := t1 _ (half_pos hε)
      obtain ⟨N,hN⟩ := t2 _ (half_pos hε)
      refine ⟨max M N, ?_⟩
      filter_upwards [hM,hN] with i hi hi'
      exact fun n hn => small_mul (hi n ((le_max_left _ _).trans hn))
        (hi' n ((le_max_right _ _).trans hn))
  continuous_inv := by
    refine continuous_iff_continuousAt.mpr fun g => convergence.mpr ?_
    obtain ⟨e,t⟩ := convergence.mp (tendsto_id (x := 𝓝 g))
    constructor
    · intro n
      filter_upwards [e n] with i hi
      exact congrArg Inv.inv hi
    · intro ε hε
      obtain ⟨N,hN⟩ := t ε hε
      refine ⟨N, ?_⟩
      filter_upwards [hN] with i hi
      exact fun n hn => small_inv (hi n hn)

instance : ContinuousSMul (CZeroGroup Z) ((n : ℕ) → Z n) where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun p =>
      tendsto_pi_nhds.mpr fun n => tendsto_nhds_of_eventually_eq ?_
    have hg := (convergence.mp (continuousAt_fst (p := p))).1 n
    have hx := discrete_limit (tendsto_pi_nhds.mp (continuousAt_snd (p := p)) n)
    filter_upwards [hg,hx] with i hi hi'
    change i.1.perm n (i.2 n) = p.1.perm n (p.2 n)
    rw [hi, hi']

/-- Every identity neighbourhood contains all permutations with sufficiently
small displacement on every factor. -/
theorem small_mem {W : Set (CZeroGroup Z)} (hw : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : CZeroGroup Z,
      (∀ n z, dist z (g.perm n z) < δ) → g ∈ W := by
  by_contra! h
  choose f hf avoid using fun k => h _ (scale_pos k)
  have ts : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto f atTop (𝓝 1) := by
    apply convergence.mpr
    constructor
    · intro n
      have agree : ∀ᶠ k in atTop, ∀ z : Z n, (f k).perm n z = z := by
        apply eventually_all.mpr
        intro z
        apply discrete_limit
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [ts.eventually_lt_const hε] with k hk
        rw [dist_comm]
        exact (hf k n z).trans hk
      exact agree.mono fun _ hk => Equiv.ext hk
    · intro ε hε
      refine ⟨0, ?_⟩
      filter_upwards [ts.eventually_lt_const hε] with k hk
      exact fun n _ z => (hf k n z).trans hk
  obtain ⟨k,hk⟩ := (ht.eventually (show ∀ᶠ g in 𝓝 (1 : CZeroGroup Z), g ∈ W from hw)).exists
  exact avoid k hk

section Swap
open Classical

def swap (n : ℕ) (z w : Z n) : CZeroGroup Z where
  perm := Function.update (1 : ∀ m, Equiv.Perm (Z m)) n (Equiv.swap z w)
  small := by
    intro ε hε
    refine ⟨n+1, fun m hm a => ?_⟩
    rw [Function.update_of_ne (Nat.ne_of_gt hm)]
    simpa using hε

omit [∀ n, Fintype (Z n)] in
theorem swap_smul (n : ℕ) (z w : Z n) (x : (m : ℕ) → Z m) :
    swap n z w • x =
      Function.update x n (if x n = z then w else if x n = w then z else x n) := by
  funext m
  change (Function.update (1 : ∀ m, Equiv.Perm (Z m)) n (Equiv.swap z w) m) (x m) = _
  by_cases h : m = n
  · subst m
    rw [Function.update_self, Function.update_self, Equiv.swap_apply_def]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    rfl

theorem swap_mem {W : Set (CZeroGroup Z)} (hw : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n (z w : Z n), dist z w < δ → swap n z w ∈ W := by
  obtain ⟨δ, hδ, h⟩ := small_mem hw
  refine ⟨δ, hδ, fun n z w d => h _ ?_⟩
  intro m a
  change dist a ((Function.update (1 : ∀ m, Equiv.Perm (Z m)) n (Equiv.swap z w) m) a) < δ
  by_cases hm : m = n
  · subst m
    rw [Function.update_self, Equiv.swap_apply_def]
    split
    · next he => rwa [he]
    · split
      · next he => rwa [he, dist_comm]
      · simpa using hδ
  · rw [Function.update_of_ne hm]
    simpa using hδ

end Swap

end CZeroGroup
end
end InvariantsUniversality.ProductsAndOrbit931
