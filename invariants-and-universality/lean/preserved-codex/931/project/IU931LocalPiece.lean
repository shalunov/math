import IU931Forward

/-! Local category tests on a set where every small move can be halved.
The tested subsets need not themselves have the Baire property. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace

universe u w

variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]

private theorem move_dist (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (a b : G) : dist (a * b⁻¹) 1 = dist a b := by
  rw [← ri b, inv_mul_cancel_right, one_mul]

theorem close_pair (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {i : ℕ} {x y z : X} (h : move (delta G (i+1)) x y)
    (h' : move (delta G (i+1)) x z) : move (delta G i) y z := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := h'
  refine ⟨k * g⁻¹, Metric.mem_ball.mpr ?_, by rw [mul_smul, inv_smul_smul]⟩
  rw [move_dist ri]
  exact (dist_triangle_right k g 1).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hk) (Metric.mem_ball.mp hg)).trans_eq
      (by rw [pow_succ, ← mul_add]; norm_num))

private theorem nonmeager_point {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {S : Set Y} (hn : ¬ IsMeagre S) :
    ∃ t ∈ S, ∀ U : Set Y, IsOpen U → t ∈ U → ¬ IsMeagre (S ∩ U) := by
  let D := {U ∈ countableBasis Y | IsMeagre (S ∩ U)}
  have cd : D.Countable := (countable_countableBasis Y).mono fun _ h => h.1
  by_contra! h
  apply hn
  apply (isMeagre_biUnion (f := fun U => S ∩ U) cd (fun _ hu => hu.2)).mono
  intro t ht
  obtain ⟨U, ho, htu, hu⟩ := h t ht
  obtain ⟨W, hw, htw, sub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open htu ho
  exact mem_iUnion₂.mpr ⟨W, ⟨hw, hu.mono (inter_subset_inter_right _ sub)⟩, ht, htw⟩

variable [PolishSpace G] [IsTopologicalGroup G]

private theorem local_transfer (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {i : ℕ} {B : Set X}
    (tight : ∀ x ∈ B, ∀ y ∈ B, move (delta G i) x y → move (delta G (i+1)) x y)
    {y z : X} (hy : y ∈ B) (hz : z ∈ B) (step : move (delta G i) y z)
    {A : Set X} (sub : A ⊆ B) (hn : ¬ IsMeagre {t ∈ delta G i | t • y ∈ A}) :
    ¬ IsMeagre {t ∈ delta G i | t • z ∈ A} := by
  obtain ⟨t, ⟨ht, htA⟩, good⟩ := nonmeager_point hn
  obtain ⟨k, hk, ek⟩ := close_pair ri (tight y hy z hz step)
    (tight y hy _ (sub htA) ⟨t, ht, rfl⟩)
  let c := t⁻¹ * k
  have eq : c • z = y := by rw [show c = t⁻¹ * k from rfl, mul_smul, ek, inv_smul_smul]
  have hit : t * c ∈ delta G i := by rwa [show c = t⁻¹ * k from rfl, mul_inv_cancel_left]
  intro hm
  apply good ((fun r => r * c) ⁻¹' delta G i)
    (Metric.isOpen_ball.preimage (continuous_mul_const c)) hit
  apply (hm.preimage_of_isOpenMap (continuous_mul_const c) (isOpenMap_mul_right c)).mono
  rintro r ⟨⟨_, hr⟩, hc⟩
  exact ⟨hc, by change (r * c) • z ∈ A; rwa [mul_smul, eq]⟩

theorem local_piece (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (i : ℕ) (B : Set X)
    (tight : ∀ x ∈ B, ∀ y ∈ B, move (delta G i) x y → move (delta G (i+1)) x y)
    (x : X) (hm : ¬ IsMeagre {g : G | g • x ∈ B}) :
    ∃ D : Set G, (¬ IsMeagre D) ∧
      (∀ g ∈ D, g • x ∈ B ∧ ¬ IsMeagre {h ∈ delta G i | h • (g • x) ∈ B}) ∧
      (∀ g ∈ D, ∀ h ∈ D, move (delta G i) (g • x) (h • x)) ∧
      ∀ g ∈ D, ∀ h ∈ D, ∀ A ⊆ B,
        ((¬ IsMeagre {t ∈ delta G i | t • (g • x) ∈ A}) ↔
         ¬ IsMeagre {t ∈ delta G i | t • (h • x) ∈ A}) := by
  let ε := (1 / 2 : ℝ) ^ i
  let D (n : ℕ) := {g : G | g • x ∈ B} ∩ Metric.ball (denseSeq G n) (ε / 2)
  have hit : ∃ n, ¬ IsMeagre (D n) := by
    by_contra! h
    apply hm
    apply (isMeagre_iUnion h).mono
    intro g hg
    have hε : 0 < ε := pow_pos (by norm_num) _
    obtain ⟨n, hn⟩ := (denseRange_denseSeq G).exists_mem_open Metric.isOpen_ball
      ⟨g, Metric.mem_ball_self (half_pos hε)⟩
    exact mem_iUnion.mpr ⟨n, hg, Metric.mem_ball.mpr ((dist_comm g _).trans_lt (Metric.mem_ball.mp hn))⟩
  obtain ⟨n, hn⟩ := hit
  have close (g) (hg : g ∈ D n) (h) (hh : h ∈ D n) : h * g⁻¹ ∈ delta G i := by
    apply Metric.mem_ball.mpr
    rw [move_dist ri]
    exact (dist_triangle_right h g (denseSeq G n)).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hh.2) (Metric.mem_ball.mp hg.2)).trans_eq (add_halves ε))
  have pair (g) (hg : g ∈ D n) (h) (hh : h ∈ D n) : move (delta G i) (g • x) (h • x) :=
    ⟨h * g⁻¹, close g hg h hh, by rw [mul_smul, inv_smul_smul]⟩
  refine ⟨D n, hn, ?_, pair, ?_⟩
  · intro g hg
    refine ⟨hg.1, fun small => hn ?_⟩
    apply (small.preimage_of_isOpenMap (continuous_mul_const g⁻¹) (isOpenMap_mul_right g⁻¹)).mono
    intro h hh
    refine ⟨close g hg h hh, ?_⟩
    change (h * g⁻¹) • (g • x) ∈ B
    rw [mul_smul, inv_smul_smul]
    exact hh.1
  · intro g hg h hh A hA
    exact ⟨local_transfer ri tight hg.1 hh.1 (pair g hg h hh) hA,
      local_transfer ri tight hh.1 hg.1 (pair h hh g hg) hA⟩

end InvariantsUniversality.ProductsAndOrbit931
