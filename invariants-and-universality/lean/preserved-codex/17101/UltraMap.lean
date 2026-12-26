import HostCategory
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
Transfer finite metric and multiplication tables from a compact limit group.
Distances in the limit are assumed to be limits of coordinate distances for
all pairs of sections. The approximating maps need not be homomorphisms.
-/

namespace IU17101

open Filter Topology

namespace FiniteTable

/-- Evaluate the target labels at any choice of nearby source labels. -/
theorem estimates {A : Type} {X Y : MG} (p : A → X) (v : A → Y) (c : X → A)
    {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ x, dist x (p (c x)) < δ / 8)
    (hp : ∀ a b, |dist (p a) (p b) - dist (v a) (v b)| < δ / 8)
    (hm : ∀ a b d, |dist (p d) (p a * p b) - dist (v d) (v a * v b)| < δ / 8) :
    (∀ x y, |dist (v (c x)) (v (c y)) - dist x y| < δ) ∧
    (∀ x y, dist (v (c (x * y))) (v (c x) * v (c y)) < δ) := by
  constructor
  · intro x y
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.mp (hp (c x) (c y))
    apply abs_sub_lt_iff.mpr
    constructor
    · linarith only [hδ, h₂, hc x, hc y, dist_triangle4_left x y (p (c x)) (p (c y))]
    · linarith only [hδ, h₁, hc x, hc y, dist_triangle4_right x y (p (c x)) (p (c y))]
  · intro x y
    have ha := (abs_sub_lt_iff.mp (hm (c x) (c y) (c (x * y)))).2
    have hb := dist_triangle (x * y) (p (c x) * y) (p (c x) * p (c y))
    rw [X.eligible.right, X.eligible.left] at hb
    have ht := dist_triangle_left (p (c (x * y))) (p (c x) * p (c y)) (x * y)
    linarith only [hδ, ha, hb, ht, hc x, hc y, hc (x * y)]

/-- A finite net from the dense range of `q`, with actual sections as labels. -/
theorem net {A : Type} {K : MG} [CompactSpace K] (q : A → K) (hd : DenseRange q)
    {r : ℝ} (hr : 0 < r) : ∃ s : Finset A, ∀ y : K, ∃ a : s, dist y (q a.val) < r := by
  have hcover : (Set.univ : Set K) ⊆ ⋃ a, Metric.ball (q a) r := by
    intro y _
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hd y r hr
    exact Set.mem_iUnion.mpr ⟨a, Metric.mem_ball.mpr ha⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a => Metric.ball (q a) r)
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s, fun y => ?_⟩
  obtain ⟨a, ha, hay⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨a, ha⟩, Metric.mem_ball.mp hay⟩

/-- Choose a point missed by the coordinate net wherever one exists. This
forms a single section, whose image has to be near a label in the limit. -/
theorem transfer_net {I A : Type} {F : Filter I} {G : I → MG} {K : MG}
    (q : (∀ i, G i) → K) (p : A → ∀ i, G i)
    (hl : ∀ x y : ∀ i, G i, Tendsto (fun i => dist (x i) (y i)) F (𝓝 (dist (q x) (q y))))
    {r R : ℝ} (hr : r < R) (hnet : ∀ y : K, ∃ a, dist y (q (p a)) < r) :
    ∀ᶠ i in F, ∀ x : G i, ∃ a, dist x (p a i) < R := by
  let bad (i : I) (x : G i) := ∀ a, R ≤ dist x (p a i)
  let z : ∀ i, G i := fun i => Classical.epsilon (bad i)
  obtain ⟨a, ha⟩ := hnet (q z)
  refine ((hl z (p a)).eventually_lt_const (ha.trans hr)).mono fun i hi x => ?_
  by_contra! hx
  have hz : bad i (z i) := Classical.epsilon_spec (p := bad i) ⟨x, hx⟩
  exact hi.not_ge (hz a)

/-- Enumerate the labels and take the first one whose open ball contains
the point. Every assignment of target values gives a Borel map. -/
theorem borel_labels {A : Type} [Countable A] {X Y : MG} (p : A → X) (v : A → Y)
    {r : ℝ} (h : ∀ x : X, ∃ a, dist x (p a) < r) :
    ∃ c : X → A, (∀ x, dist x (p (c x)) < r) ∧
      @Measurable X Y (borel X) (borel Y) (fun x => v (c x)) := by
  classical
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have : Nonempty A := (h 1).nonempty
  obtain ⟨u, hu⟩ := exists_surjective_nat A
  have hc (x : X) : ∃ n : ℕ, dist x (p (u n)) < r := by
    obtain ⟨a, ha⟩ := h x
    obtain ⟨n, rfl⟩ := hu a
    exact ⟨n, ha⟩
  refine ⟨fun x => u (Nat.find (hc x)), fun x => Nat.find_spec (hc x), ?_⟩
  exact (measurable_from_nat (f := fun n => v (u n))).comp
    (measurable_find hc fun n => (Metric.isOpen_ball (x := p (u n)) (ε := r)).measurableSet)

end FiniteTable

/-- Transfer a compact group limit to Borel approximate maps on the factors. -/
theorem ultra_borel_approx {I : Type} {U : Ultrafilter I} {G : I → MG} {K : MG}
    [CompactSpace K] (q : (∀ i, G i) →* K) (hd : DenseRange q)
    (hl : ∀ x y : ∀ i, G i,
      Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (q x) (q y))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in (U : Filter I), ∃ f : G i → K,
      @Measurable (G i) K (borel (G i)) (borel K) f ∧
      (∀ x y, |dist (f x) (f y) - dist x y| < δ) ∧
      (∀ x y, dist (f (x * y)) (f x * f y) < δ) := by
  obtain ⟨s, hs⟩ := FiniteTable.net (K := K) q hd (show 0 < δ / 10 by linarith)
  let p (a : s) := a.val
  have hnet := FiniteTable.transfer_net (G := G) (K := K) q p hl
    (show δ / 10 < δ / 8 by linarith) hs
  have pair (x y : ∀ i, G i) : ∀ᶠ i in (U : Filter I),
      |dist (x i) (y i) - dist (q x) (q y)| < δ / 8 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hl x y) (δ / 8) (by linarith)
  have hp : ∀ᶠ i in (U : Filter I), ∀ a b : s,
      |dist (p a i) (p b i) - dist (q (p a)) (q (p b))| < δ / 8 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => pair (p a) (p b)
  have hm : ∀ᶠ i in (U : Filter I), ∀ a b d : s,
      |dist (p d i) (p a i * p b i) - dist (q (p d)) (q (p a) * q (p b))| < δ / 8 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun d => ?_
    simpa only [Pi.mul_apply, map_mul] using pair (p d) (p a * p b)
  filter_upwards [hnet, hp, hm] with i hn hpair hmul
  obtain ⟨c, hc, hmeas⟩ := FiniteTable.borel_labels (X := G i) (Y := K)
    (fun a => p a i) (fun a => q (p a)) hn
  exact ⟨fun x => q (p (c x)), hmeas, FiniteTable.estimates (X := G i) (Y := K)
    (fun a => p a i) (fun a => q (p a)) c hδ hc hpair hmul⟩

/-- Forget measurability when only the two estimates are needed. -/
theorem ultra_approx {I : Type} {U : Ultrafilter I} {G : I → MG} {K : MG}
    [CompactSpace K] (q : (∀ i, G i) →* K) (hd : DenseRange q)
    (hl : ∀ x y : ∀ i, G i,
      Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (q x) (q y))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in (U : Filter I), ∃ f : G i → K,
      (∀ x y, |dist (f x) (f y) - dist x y| < δ) ∧
      (∀ x y, dist (f (x * y)) (f x * f y) < δ) := by
  filter_upwards [ultra_borel_approx q hd hl δ hδ] with i hi
  obtain ⟨f, _, h⟩ := hi
  exact ⟨f, h⟩

end IU17101
