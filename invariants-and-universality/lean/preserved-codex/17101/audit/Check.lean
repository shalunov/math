import Endpoint

open scoped Cardinal
open IU17101

#print InvariantsUniversality.LCLower.Eligible
#print MG
#print Receives
#print Comp
#print HasNet
#print CommonHost
#print UniformTB
#print Dominates
#print dominatingNumber
#print Covers
#print Joint
#print Printed17101
#print printed_17_10_1
#check InvariantsUniversality.LCLower.countable_received
#check common_iff_uniform
#check compact_joint
#check locally_compact_joint

-- Re-state all final arrows and both cardinal minima without the project abbreviations.
example :
    (∀ C : Set MG, (∀ G ∈ C, CompactSpace G) →
      ((∃ H : MG, CompactSpace H ∧ ∀ G ∈ C, ∃ f : G →* H, Isometry f) ↔
       (∀ r : ℝ, 0 < r → ∃ m : ℕ, ∀ G ∈ C,
          ∃ t : Fin m → G, ∀ x : G, ∃ j, dist x (t j) < r))) ∧
    ((∃ (I : Type) (H : I → MG), #I = dominatingNumber ∧
       (∀ i, CompactSpace (H i)) ∧
       ∀ G : MG, CompactSpace G → ∃ i, ∃ f : G →* H i, Isometry f) ∧
      (∀ (I : Type) (H : I → MG),
        ((∀ i, CompactSpace (H i)) ∧
          ∀ G : MG, CompactSpace G → ∃ i, ∃ f : G →* H i, Isometry f) →
        dominatingNumber ≤ #I)) ∧
    ((∃ (I : Type) (H : I → MG), #I = 𝔠 ∧
       ∀ G : MG, ∃ i, ∃ f : G →* H i, Isometry f) ∧
      (∀ (I : Type) (H : I → MG),
        (∀ G : MG, ∃ i, ∃ f : G →* H i, Isometry f) → 𝔠 ≤ #I)) := by
  obtain ⟨h, hc, hl⟩ := printed_17_10_1
  obtain ⟨⟨I, H, he, _, hu⟩, hm⟩ := hl
  exact ⟨fun C hC => h C (fun G hG => hC G hG), hc,
    ⟨I, H, he, fun G => hu G (Set.mem_univ _)⟩,
    fun J K hK => hm J K ⟨fun _ => Set.mem_univ _, fun G _ => hK G⟩⟩

#print axioms IU17101.uniform_limit
#print axioms IU17101.LocalContractions
#print axioms IU17101.finite_of_ultra
#print axioms IU17101.local_to_menus
#print axioms IU17101.BinaryGrid.block_card
#print axioms IU17101.BinaryGrid.guest
#print axioms IU17101.BinaryGrid.compact_guest
#print axioms IU17101.BinaryGrid.point
#print axioms IU17101.BinaryGrid.point_near
#print axioms IU17101.BinaryGrid.point_separated
#print axioms IU17101.BinaryGrid.packing_bound
#print axioms IU17101.BinaryGrid.profile
#print axioms IU17101.BinaryGrid.local_profile
#print axioms IU17101.compact_lower
#print axioms IU17101.compact_quotient
#print axioms IU17101.rescale
#print axioms IU17101.power_margin
#print axioms IU17101.correct
#print axioms IU17101.defect_average
#print axioms IU17101.local_contractions
#print axioms IU17101.compact_positive
#print axioms IU17101.common_iff_uniform
#print axioms IU17101.compact_joint
#print axioms IU17101.printed_17_10_1
#print axioms IU17101.persistent_directions
#print axioms IU17101.fractional
#print axioms IU17101.haar_average
#print axioms IU17101.hilbert_action
#print axioms IU17101.Receives
#print axioms IU17101.Dominates
#print axioms IU17101.iterate_defect
#print axioms IU17101.Comp
#print axioms IU17101.Covers
#print axioms IU17101.Joint
#print axioms IU17101.joint_of_bounds
#print axioms IU17101.wreathGuest
#print axioms IU17101.locally_compact_joint
#print axioms IU17101.dominatingNumber
#print axioms IU17101.dominating_witness
#print axioms IU17101.compact_minimal
#print axioms IU17101.Dominates.infinite
#print axioms IU17101.pointwise_family
#print axioms IU17101.compact_joint_of_common
#print axioms IU17101.Printed17101
#print axioms IU17101.MG.complete
#print axioms IU17101.LCCode.sample
#print axioms IU17101.LCCode.dense
#print axioms IU17101.LCCode.code
#print axioms IU17101.LCCode.triple
#print axioms IU17101.LCCode.pair
#print axioms IU17101.LCCode.extend
#print axioms IU17101.LCCode.receives
#print axioms IU17101.lc_upper
#print axioms IU17101.Linear
#print axioms IU17101.SeparatesPoints
#print axioms IU17101.linear_estimate
#print axioms IU17101.Representation.product
#print axioms IU17101.Representation.small_kernel
#print axioms IU17101.Representation.linear_of_quotient
#print axioms IU17101.linear_quotient
#print axioms IU17101.Contracts
#print axioms IU17101.FiniteMenus
#print axioms IU17101.finite_product_host
#print axioms IU17101.level_of_menus
#print axioms IU17101.host_of_menus
#print axioms IU17101.HasNet
#print axioms IU17101.UniformTB
#print axioms IU17101.CommonHost
#print axioms IU17101.HasNet.mono
#print axioms IU17101.compact_net
#print axioms IU17101.HasNet.pull
#print axioms IU17101.commonHost_uniform
#print axioms IU17101.rad
#print axioms IU17101.rad_pos
#print axioms IU17101.rad_zero
#print axioms IU17101.rad_anti
#print axioms IU17101.rad_limit
#print axioms IU17101.ProfileClass
#print axioms IU17101.profile_uniform
#print axioms IU17101.peter_weyl
#print axioms IU17101.exists_power_scale
#print axioms IU17101.dist_pow_one_le
#print axioms IU17101.power_bound
#print axioms IU17101.PowerTest.nearby
#print axioms IU17101.PowerTest.rounding
#print axioms IU17101.PowerTest.vector_error
#print axioms IU17101.power_test
#print axioms IU17101.ProductMetric.head
#print axioms IU17101.ProductMetric.head_nonneg
#print axioms IU17101.ProductMetric.head_le
#print axioms IU17101.ProductMetric.le_head
#print axioms IU17101.ProductMetric.cost
#print axioms IU17101.ProductMetric.cost_le
#print axioms IU17101.ProductMetric.cost_eq
#print axioms IU17101.ProductMetric.cost_triangle
#print axioms IU17101.ProductMetric.cost_pos
#print axioms IU17101.ProductMetric.continuous_head
#print axioms IU17101.ProductMetric.head_self
#print axioms IU17101.ProductMetric.compatible
#print axioms IU17101.exists_product_metric
#print axioms IU17101.Projection.step
#print axioms IU17101.Projection.partial_sum
#print axioms IU17101.projection
#print axioms IU17101.topology_of_weaker
#print axioms IU17101.regularize
#print axioms IU17101.retract_average
#print axioms IU17101.separates_on_subspace
#print axioms IU17101.spectral
#print axioms IU17101.stable
#print axioms IU17101.compact_completion
#print axioms IU17101.topGroup_of_biinvariant
#print axioms IU17101.ultra_group
#print axioms IU17101.FiniteTable.estimates
#print axioms IU17101.FiniteTable.net
#print axioms IU17101.FiniteTable.transfer_net
#print axioms IU17101.FiniteTable.borel_labels
#print axioms IU17101.ultra_borel_approx
#print axioms IU17101.ultra_approx
