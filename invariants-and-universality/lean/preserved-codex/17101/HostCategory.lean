import LocallyCompactLower

/-!
The category of §17.10. Objects have a fixed compatible metric, bounded by one and invariant
on both sides. Throughout, the host is the first argument and an arrow goes into the host.
-/
namespace IU17101

open InvariantsUniversality.LCLower
open Filter

structure MG where
  carrier : Type
  grp : Group carrier
  met : MetricSpace carrier
  eligible : @Eligible carrier grp met

instance : CoeSort MG Type := ⟨MG.carrier⟩
attribute [instance] MG.grp MG.met
instance (G : MG) : IsTopologicalGroup G := G.eligible.topGroup
instance (G : MG) : TopologicalSpace.SeparableSpace G := G.eligible.separable
instance (G : MG) : LocallyCompactSpace G := G.eligible.locallyCompact

def Receives (H G : MG) : Prop := ∃ f : G →* H, Isometry f

def Dominates (D : Set (ℕ → ℕ)) : Prop := ∀ f : ℕ → ℕ, ∃ g ∈ D, ∀ᶠ n in Filter.atTop, f n ≤ g n

end IU17101
