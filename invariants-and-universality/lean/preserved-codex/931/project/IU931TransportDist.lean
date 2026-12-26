import IU931Gao

/-! Grebík, Proposition 2.10, parts (1)–(3). The extended distance is
defined on the original action space, before any pullback along a tree. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace
open HKLColoring (graphOf)
open scoped ENNReal

universe u w

noncomputable def transportDist (G : Type w) [Group G] [MetricSpace G]
    {X : Type u} [MulAction G X] (x y : X) : ℝ≥0∞ :=
  ⨅ g : G, ⨅ _ : g • x = y, edist g 1

variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]

theorem transport_le {x y : X} {g : G} (h : g • x = y) :
    transportDist G x y ≤ edist g 1 :=
  iInf_le_of_le g (iInf_le_of_le h le_rfl)

private theorem transport_test {x y : X} {r : ℝ} :
    transportDist G x y < ENNReal.ofReal r ↔ move (Metric.ball (1 : G) r) x y := by
  rw [transportDist, iInf_lt_iff]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨e,lt⟩ := iInf_lt_iff.mp h
    exact ⟨g,Metric.mem_ball.mpr (edist_lt_ofReal.mp lt),e⟩
  · rintro ⟨g,h,e⟩
    exact ⟨g,iInf_lt_iff.mpr ⟨e,edist_lt_ofReal.mpr (Metric.mem_ball.mp h)⟩⟩

theorem transport_lt {x y : X} {r : ℝ} (_hr : 0 < r) :
    transportDist G x y < ENNReal.ofReal r ↔ move (Metric.ball (1 : G) r) x y :=
  transport_test

theorem transport_finite (x y : X) :
    transportDist G x y < ⊤ ↔ orbitRel G x y := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := iInf_lt_iff.mp h
    obtain ⟨e,_⟩ := iInf_lt_iff.mp hg
    exact ⟨g,e⟩
  · rintro ⟨g,e⟩
    exact lt_of_le_of_lt (transport_le e) (edist_lt_top g _)

theorem transport_self (x : X) : transportDist G x x = 0 := by
  exact le_antisymm ((transport_le (one_smul G x)).trans_eq (edist_self _)) bot_le

theorem transport_symm (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (x y : X) : transportDist G x y = transportDist G y x := by
  have rev (u v : X) : transportDist G u v ≤ transportDist G v u := by
    refine le_iInf fun g => le_iInf fun hg => ?_
    have inv : g⁻¹ • u = v := by rw [← hg, inv_smul_smul]
    apply (transport_le inv).trans_eq
    rw [edist_dist, edist_dist, ← ri g g⁻¹ 1, inv_mul_cancel, one_mul, dist_comm]
  exact le_antisymm (rev x y) (rev y x)

theorem transport_triangle (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (x y z : X) : transportDist G x z ≤ transportDist G x y + transportDist G y z := by
  unfold transportDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun g => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hg => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun h => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hh => ?_
  have act : (h * g) • x = z := by rw [mul_smul, hg, hh]
  apply (transport_le act).trans
  have eq : edist (h * g) g = edist h 1 := by
    rw [edist_dist, edist_dist, ← ri g h 1, one_mul]
  rw [add_comm, ← eq]
  exact edist_triangle _ _ _

theorem transport_borel [PolishSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X)))) (r : ℝ) :
    MeasurableSet {p : X × X | transportDist G p.1 p.2 < ENNReal.ofReal r} := by
  simp only [transport_test]
  exact move_open_borel bor Metric.isOpen_ball

section Cover
variable [SeparableSpace G]

private def patch (G : Type w) [Group G] [MetricSpace G] [SeparableSpace G]
    {X : Type u} [MulAction G X] (x : X) (r : ℝ) (n : ℕ) : Set X :=
  {y | transportDist G (denseSeq G n • x) y < ENNReal.ofReal (r / 2)}

private theorem patch_cover (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (x : X) {r : ℝ} (hr : 0 < r) :
    {y | transportDist G x y < ⊤} = ⋃ n, patch G x r n ∧
      ∀ n, ∀ y ∈ patch G x r n, ∀ z ∈ patch G x r n,
        transportDist G y z < ENNReal.ofReal r := by
  have pos := half_pos hr
  constructor
  · ext y
    rw [mem_ofPred_eq, transport_finite, mem_iUnion]
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq G) g (r/2) pos
      refine ⟨n, (transport_lt pos).mpr ⟨g * (denseSeq G n)⁻¹, Metric.mem_ball.mpr ?_, ?_⟩⟩
      · rw [← ri (denseSeq G n), inv_mul_cancel_right, one_mul]
        exact hn
      · rw [mul_smul, inv_smul_smul]
    · rintro ⟨n,hn⟩
      obtain ⟨g,_,e⟩ := (transport_lt pos).mp hn
      exact ⟨g * denseSeq G n, (mul_smul _ _ _).trans e⟩
  · intro n y hy z hz
    apply lt_of_le_of_lt (transport_triangle ri y (denseSeq G n • x) z)
    rw [transport_symm ri y]
    have h := ENNReal.add_lt_add hy hz
    rwa [← ENNReal.ofReal_add pos.le pos.le, add_halves] at h

theorem transport_separable (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ A : ℕ → Set X, {y | transportDist G x y < ⊤} = ⋃ n, A n ∧
      ∀ n, ∀ y ∈ A n, ∀ z ∈ A n, transportDist G y z < ENNReal.ofReal r :=
  ⟨patch G x r, patch_cover ri x hr⟩

end Cover

theorem transport_borel_cover [PolishSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ {y | transportDist G x y < ⊤} = ⋃ n, A n ∧
      ∀ n, ∀ y ∈ A n, ∀ z ∈ A n, transportDist G y z < ENNReal.ofReal r :=
  ⟨patch G x r, fun n => (transport_borel bor (r/2)).preimage
    (measurable_const (a := denseSeq G n • x) |>.prodMk measurable_id), patch_cover ri x hr⟩

end InvariantsUniversality.ProductsAndOrbit931
