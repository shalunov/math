import IU931TransportDist

/-! Grebík, Proposition 2.10(4). A topological limit of a sequence
Cauchy in the transporter distance is also its limit in that distance. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Filter
open scoped Topology

universe u w
variable {G : Type w} [Group G] [MetricSpace G] [CompleteSpace G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- Lift a sequence with summable jumps to the group, starting at 1.
The radius bound passes to the limit as a weak inequality. -/
private theorem geometric_transport (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {z : ℕ → X} {y : X} (lim : Tendsto z atTop (𝓝 y)) {C : ℝ}
    (step : ∀ i : ℕ, move (Metric.ball (1 : G) (C / 2 / 2 ^ i)) (z i) (z (i+1))) :
    ∃ g : G, dist g 1 ≤ C ∧ g • z 0 = y := by
  choose h small acts using step
  let T (i : ℕ) := {g : G // g • z 0 = z i}
  let p : ∀ i, T i := Nat.rec (motive := T) ⟨1, one_smul G _⟩
    (fun i t => ⟨h i * t.val, by rw [mul_smul, t.property, acts i]⟩)
  have jumps (i : ℕ) : dist (p i).val (p (i+1)).val ≤ C / 2 / 2 ^ i := by
    change dist (p i).val (h i * (p i).val) ≤ _
    have eq := ri (p i).val 1 (h i)
    rw [one_mul, dist_comm (1 : G) (h i)] at eq
    exact eq.trans_le (Metric.mem_ball.mp (small i)).le
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two jumps)
  have limAct : Tendsto (fun i => (p i).val • z 0) atTop (𝓝 (g • z 0)) :=
    hg.smul tendsto_const_nhds
  refine ⟨g, ?_, tendsto_nhds_unique (limAct.congr' (Eventually.of_forall
    (fun i => (p i).property))) lim⟩
  rw [dist_comm]
  exact dist_le_of_le_geometric_two_of_tendsto₀ jumps hg

theorem transport_limit (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {x : ℕ → X} {y : X} (lim : Tendsto x atTop (𝓝 y))
    (cau : ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      transportDist G (x n) (x m) < ENNReal.ofReal r) :
    ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, transportDist G (x n) y < ENNReal.ofReal r := by
  intro r hr
  let b (i : ℕ) := r / 2 / 2 / 2 ^ i
  have pos (i) : 0 < b i := by unfold b; positivity
  choose N bound using fun i => cau (b i) (pos i)
  refine ⟨N 0, ?_⟩
  intro n hn
  -- Start at the specified tail term. Every later index passes the two
  -- thresholds for its incoming and outgoing jumps.
  let t : ℕ → ℕ
    | 0 => n
    | i+1 => max (i+1) (max (N i) (N (i+1)))
  have late (i : ℕ) : N i ≤ t i := by
    cases i with
    | zero => exact hn
    | succ i => exact (le_max_right _ _).trans (le_max_right _ _)
  have cofinal : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    exact hi.trans (by cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact le_max_left _ _)
  have steps (i : ℕ) : move (Metric.ball (1 : G) (b i)) (x (t i)) (x (t (i+1))) :=
    (transport_lt (pos i)).mp (bound i _ (late i) _
      ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨g,hg,act⟩ := geometric_transport ri (lim.comp cofinal) (C := r / 2) steps
  exact (transport_lt hr).mpr ⟨g, Metric.mem_ball.mpr (hg.trans_lt (half_lt_self hr)), act⟩

end InvariantsUniversality.ProductsAndOrbit931
