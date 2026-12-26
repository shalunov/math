import Endpoint
open IU17101 InvariantsUniversality.LCLower

-- A compact metric group with these two invariances and bound fits without extra hypotheses.
example (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (b : ∀ x y : G, dist x y ≤ 1)
    (l : ∀ a x y : G, dist (a * x) (a * y) = dist x y)
    (r : ∀ a x y : G, dist (x * a) (y * a) = dist x y) : Eligible G :=
  ⟨inferInstance, inferInstance, inferInstance, b, l, r⟩

-- Reception includes an injective, continuous group homomorphism preserving the given distance.
example (G H : MG) (h : Receives H G) :
    ∃ f : G →* H, Function.Injective f ∧ Continuous f ∧
      ∀ x y : G, dist (f x) (f y) = dist x y := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.injective, hf.continuous, hf.dist_eq⟩
