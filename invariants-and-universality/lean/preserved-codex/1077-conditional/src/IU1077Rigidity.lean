import IU1077Equivariance

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory InvariantsUniversality.RankCut

variable {G D K : Type} [Group G] [Group D] [Group K] [Infinite D] [Countable K]

/-- Kazhdan rigidity supplies a bridge. The path between the two copies is
the finite chain of equivariant binary coordinate changes. -/
theorem kazhdan_bridge (i : D →* G) (hi : Injective i) (hk : Kazhdan D)
    (c : Cocycle G K) : ∃ φ, Bridge i c φ := by
  have : Infinite G := Infinite.of_injective i hi
  let : MeasurableSpace K := ⊤
  let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  obtain ⟨S,ε,he,hk'⟩ := close_invariant hk (1/2) (by norm_num)
  by_contra! h
  obtain ⟨A,B,ma,mb,hc,hn⟩ := close_pair i c h (S.image Inv.inv) (ε^2 / 2) (by positivity)
  let W := skew i c ma mb
  have close (d : D) (hd : d ∈ S) : ‖W.koopman d (start G K) - start G K‖ < ε := by
    have h1 := hc d⁻¹ (Finset.mem_image_of_mem _ hd)
    have h2 := displacement i c ma mb d
    change ‖W.koopman d (start G K) - start G K‖^2 ≤ _ at h2
    nlinarith
  obtain ⟨w,hw,hfix⟩ := hk' _ W.koopman (start G K) close
  exact hn (invariant_graph i hi c ma mb w hw hfix)

/-- Binary Bernoulli cocycle superrigidity for a countable target and
an infinite normal subgroup with Kazhdan's property. -/
theorem bernoulli_rigidity (i : D →* G) (hi : Injective i) (hk : Kazhdan D)
    (hn : ∀ g : G, ∃ α : D →* D, ∀ d, g * i d = i (α d) * g)
    (c : Cocycle G K) : ∃ (π : G →* K) (t : Shots G → K), Untwists c π t := by
  obtain ⟨φ,hφ⟩ := kazhdan_bridge i hi hk c
  exact bridge_untwists i hi hn c φ hφ

/-- The finite-kernel consequence needed for §10.7.7. The action and
target group are arbitrary. Reflection is used for countable fibres. -/
theorem finite_kernel [Countable G] (i : D →* G) (hi : Injective i) (hk : Kazhdan D)
    (hn : ∀ g : G, ∃ α : D →* D, ∀ d, g * i d = i (α d) * g)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [MulAction K X]
    [MeasurableConstSMul K X] [IsCancelSMul K X]
    (f : Shots G → X) (hr : BorelReduction (bernoulli G) (MulAction.orbitRel K X) f) :
    ∃ π : G →* K, Finite π.ker := by
  obtain ⟨c,hc⟩ := extract_cocycle hr
  obtain ⟨π,t,ht⟩ := bernoulli_rigidity i hi hk hn c
  exact ⟨π,kernel_finite hr c hc π t ht⟩

end
end IU1077
