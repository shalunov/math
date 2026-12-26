module
public import OmittedMetrizableGroupsExact
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup.Metric
open IU.FixedGroupHosts
open Topology TopologicalSpace Filter
open scoped Topology Uniformity Cardinal

/-- At the identity there is a basis of conjugation-invariant neighborhoods. -/
def SmallInvariantNeighborhoods (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧
    ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V

/-- The host belongs to the same class as the guests. -/
def ExistsUniversalMetrizableSIN (κ : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (gH : Group H) (tH : TopologicalSpace H),
    letI := gH
    letI := tH
    MetrizableSpace H ∧ IsTopologicalGroup H ∧ SmallInvariantNeighborhoods H ∧
    WeightExactly H κ ∧
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [MetrizableSpace G] [IsTopologicalGroup G],
      SmallInvariantNeighborhoods G → WeightAtMost G κ →
        ∃ f : G →* H, Topology.IsEmbedding f

def BiInvariant (G : Type u) [Group G] [Dist G] : Prop :=
  (∀ g x y : G, dist (g * x) (g * y) = dist x y) ∧
  (∀ g x y : G, dist (x * g) (y * g) = dist x y)

/-- Doucha, Corollary 3.3, at the given cardinal. The metric host has weight κ.
The density bound on a guest is witnessed by an actual dense set. -/
def DouchaAt (κ : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
    letI := gH
    letI := mH
    IsTopologicalGroup H ∧ BiInvariant H ∧ WeightExactly H κ ∧
    ∀ (G : Type u) [Group G] [MetricSpace G] [IsTopologicalGroup G],
      BiInvariant G → (∃ D : Set G, Dense D ∧ #D ≤ κ) →
        ∃ f : G →* H, Isometry f

theorem discrete_smallInvariantNeighborhoods (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] : SmallInvariantNeighborhoods G := by
  intro U hU
  refine ⟨{1}, (isOpen_discrete _).mem_nhds (Set.mem_singleton _),
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), ?_⟩
  intro g x hx
  rw [Set.mem_singleton_iff.mp hx]
  simp

/-- A discrete omitted group from §16.4.9 is already a SIN guest. -/
theorem not_existsUniversalMetrizableSIN {κ : Cardinal.{u}}
    (hc : Cardinal.continuum = κ) (hs : κ.IsSingular) :
    ¬ ExistsUniversalMetrizableSIN κ := by
  subst κ
  rintro ⟨H, gH, tH, hM, _, _, hW, hu⟩
  let := gH
  let := tH
  let := hM
  have hI : #(ULift.{u} Unit) ≤ (Cardinal.continuum : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_unit, Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans hs.aleph0_le
  obtain ⟨S, gS, tS, hD, hM', hT, hWS, hn⟩ :=
    singular_continuum_discrete_omission hs hI (fun _ : ULift.{u} Unit => H)
      (fun _ => hW.1)
  let := gS
  let := tS
  let := hD
  let := hM'
  let := hT
  obtain ⟨B, hB, hcard⟩ := hWS.1
  obtain ⟨f, hf⟩ := hu S (discrete_smallInvariantNeighborhoods S)
    ⟨B, hB, hcard.trans (Order.succ_le_of_lt hs.cof_ord_lt)⟩
  exact hn (ULift.up ()) ⟨f, hf.injective⟩

theorem BiInvariant.smallInvariantNeighborhoods {G : Type u} [Group G] [MetricSpace G]
    (h : BiInvariant G) : SmallInvariantNeighborhoods G := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball (1 : G) ε, Metric.ball_mem_nhds _ hε, hsub, ?_⟩
  intro g x hx
  have he : dist (g * x * g⁻¹) 1 = dist x 1 := by
    calc
      _ = dist (g * x * g⁻¹) (g * 1 * g⁻¹) := by simp
      _ = dist (g * x) (g * 1) := h.2 _ _ _
      _ = dist x 1 := h.1 _ _ _
  rwa [Metric.mem_ball, he]

private theorem truncated_triangle {G : Type u} [MetricSpace G] (x y z : G) :
    min (dist x z) 1 ≤ min (dist x y) 1 + min (dist y z) 1 := by
  rcases le_total (dist x y) 1 with hxy | hxy
  · rw [min_eq_left hxy]
    rcases le_total (dist y z) 1 with hyz | hyz
    · rw [min_eq_left hyz]
      exact (min_le_left _ _).trans (dist_triangle x y z)
    · rw [min_eq_right hyz]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
  · rw [min_eq_right hxy]
    exact (min_le_right _ _).trans
      (le_add_of_nonneg_right (le_min dist_nonneg zero_le_one))

/-- Metrize the right uniformity, truncate the distance at one, then take
the supremum over all left and right translates. The invariant neighborhoods
ensure the supremum induces the original topology. -/
theorem compatible_biInvariant_metric (G : Type u) [Group G] [t : TopologicalSpace G]
    [MetrizableSpace G] [IsTopologicalGroup G] (h : SmallInvariantNeighborhoods G) :
    ∃ m : MetricSpace G, letI := m
      t = m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧ BiInvariant G := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : IsCountablyGenerated (𝓤 G) := by
    rw [uniformity_eq_comap_nhds_one' G]
    infer_instance
  let : MetricSpace G := UniformSpace.metricSpace G
  let tr (x y : G) (p : G × G) := min (dist (p.1 * x * p.2) (p.1 * y * p.2)) 1
  let D (x y : G) : ℝ := ⨆ p, tr x y p
  have hle (x y : G) (p : G × G) : tr x y p ≤ D x y :=
    le_ciSup (f := tr x y) (show BddAbove (Set.range (tr x y)) from
      ⟨1, by rintro _ ⟨q, rfl⟩; exact min_le_right _ _⟩) p
  have hmin (x y : G) : min (dist x y) 1 ≤ D x y := by
    simpa only [tr, one_mul, mul_one] using hle x y (1, 1)
  have hself (x : G) : D x x = 0 := by
    simp [D, tr]
  have hsymm (x y : G) : D x y = D y x := by
    unfold D
    apply iSup_congr
    intro p
    exact congrArg (fun r : ℝ => min r 1) (dist_comm _ _)
  have htri (x y z : G) : D x z ≤ D x y + D y z := by
    refine ciSup_le fun p => ?_
    exact (truncated_triangle (p.1 * x * p.2) (p.1 * y * p.2) (p.1 * z * p.2)).trans
      (add_le_add (hle x y p) (hle y z p))
  have hsep (x y : G) (he : D x y = 0) : x = y := by
    by_contra hne
    exact ((lt_min (dist_pos.mpr hne) one_pos).trans_le (hmin x y)).ne he.symm
  have htop (s : Set G) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
    constructor
    · intro hs x hx
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
      refine ⟨min ε 1, lt_min hε one_pos, fun y hy => hsub ?_⟩
      have hlt := (hmin x y).trans_lt hy
      rw [Metric.mem_ball, dist_comm y x]
      exact ((min_lt_iff.mp hlt).resolve_right (min_le_right ε 1).not_gt).trans_le
        (min_le_left _ _)
    · intro hs
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      obtain ⟨ε, hε, hsub⟩ := hs x hx
      obtain ⟨δ, hδ, hδε⟩ := exists_between hε
      have hmem : {p : G × G | dist p.1 p.2 < δ} ∈ 𝓤 G := Metric.dist_mem_uniformity hδ
      rw [uniformity_eq_comap_nhds_one' G] at hmem
      obtain ⟨U, hU, hsmall⟩ := mem_comap.mp hmem
      obtain ⟨V, hV, hVU, hconj⟩ := h U hU
      rw [← nhds_translation_mul_inv x]
      refine mem_comap.mpr ⟨V, hV, fun y hy => hsub y (lt_of_le_of_lt ?_ hδε)⟩
      refine ciSup_le fun p => (min_le_left _ _).trans (le_of_lt ?_)
      apply hsmall (a := (p.1 * x * p.2, p.1 * y * p.2))
      change p.1 * y * p.2 * (p.1 * x * p.2)⁻¹ ∈ U
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, mul_inv_rev, ← mul_assoc,
        mul_assoc p.1 y]
      exact hVU (hconj p.1 _ hy)
  refine ⟨MetricSpace.ofDistTopology D hself hsymm htri htop hsep, rfl, ?_, ?_⟩
  · intro g x y
    change D (g * x) (g * y) = D x y
    apply le_antisymm
    · refine ciSup_le fun p => ?_
      simpa only [tr, mul_assoc] using hle x y (p.1 * g, p.2)
    · refine ciSup_le fun p => ?_
      simpa only [tr, mul_assoc, inv_mul_cancel_left] using
        hle (g * x) (g * y) (p.1 * g⁻¹, p.2)
  · intro g x y
    change D (x * g) (y * g) = D x y
    apply le_antisymm
    · refine ciSup_le fun p => ?_
      simpa only [tr, mul_assoc] using hle x y (p.1, g * p.2)
    · refine ciSup_le fun p => ?_
      simpa only [tr, mul_assoc, mul_inv_cancel_left] using
        hle (x * g) (y * g) (p.1, g⁻¹ * p.2)

/-- Forgetting metric structure in the cited isometric universality result
yields the topological assertion, with the host still metrizable SIN. -/
theorem existsUniversalMetrizableSIN_of_doucha {κ : Cardinal.{u}} (hd : DouchaAt κ) :
    ExistsUniversalMetrizableSIN κ := by
  obtain ⟨H, gH, mH, hT, hB, hW, hu⟩ := hd
  let := gH
  let := mH
  refine ⟨H, gH, inferInstance, inferInstance, hT, hB.smallInvariantNeighborhoods, hW, ?_⟩
  intro G gG tG hM hG hS hκ
  obtain ⟨m, hm, hB'⟩ := compatible_biInvariant_metric G hS
  let : MetricSpace G := m.replaceTopology hm
  obtain ⟨f, hf⟩ := hu G hB' (dense_set_of_small_basis hκ)
  exact ⟨f, hf.isEmbedding⟩

end InvariantsUniversality.OmittedGroup.Metric

#print axioms InvariantsUniversality.OmittedGroup.Metric.not_existsUniversalMetrizableSIN
#print axioms InvariantsUniversality.OmittedGroup.Metric.compatible_biInvariant_metric
#print axioms InvariantsUniversality.OmittedGroup.Metric.existsUniversalMetrizableSIN_of_doucha
