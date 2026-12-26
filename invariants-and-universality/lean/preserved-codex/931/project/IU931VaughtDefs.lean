import IUBorelCategoryStock

/-! Basic Vaught transforms and the topology they generate. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace

universe u w

def vaught {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [MulAction G X]
    (A : Set X) (W : Set G) : Set X :=
  {x | ¬ IsMeagre ({g : G | g • x ∈ A} ∩ W)}

@[instance_reducible] def vTopology (G : Type w) [Group G] [TopologicalSpace G] [PolishSpace G]
    {X : Type u} [MulAction G X] (B : Set (Set X)) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {S | ∃ A ∈ B, ∃ W ∈ countableBasis G, S = vaught A W}

end InvariantsUniversality.ProductsAndOrbit931
