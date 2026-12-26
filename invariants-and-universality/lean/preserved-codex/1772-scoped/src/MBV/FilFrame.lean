import MBV.FilClosed
import MBV.FilCharts
import MBV.FilVector
import MBV.FilComponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

/-- D before the shared-neighborhood lift. The same-entry and cross-entry
tests are ordinary induced adjacency, with degrees retained as labels. -/
structure FirstHost (P : Type u) [Preorder P] (ρ k : Cardinal.{u}) (W : Type u) where
  node : W → CardTail ρ k true
  deg : W → DegCode ρ
  graph : BooleanSimpleGraph (PosetRO P) W
  small : ∀ b : Cardinal.{u}, k ≤ b → #{x | entry (node x) ≤ b} ≤ b
  high : ∀ x y, entry (node x) < entry (node y) →
    degValue (deg x) < entry (node y) → graph.bit x y = ⊥

variable {W : Type u}
namespace FirstHost
variable (H : FirstHost P ρ k W)
abbrev lvl (x : W) := entry (H.node x)
abbrev val (x : W) := degValue (H.deg x)
end FirstHost

/-- Guest placed in D by the filtration addresses. -/
structure Placed (H : FirstHost P ρ k W) (G : BooleanSimpleGraph B V) (f : V → W → B) : Prop where
  total : Functional f
  inj : ∀ x y z, x ≠ y → Disjoint (f x z) (f y z)
  signs : ∀ x y a b, f x a ⊓ f y b ⊓ G.bit x y = f x a ⊓ f y b ⊓ H.graph.bit a b
  degree : ∀ x a, f x a ≤ starDegree G x (H.deg a)

def FirstUniversal (H : FirstHost P ρ k W) (l : Levels ρ) : Prop :=
  ∀ G : BooleanSimpleGraph B V, Capped l G → ∃ f, Placed H G f

/-- A copy may have spare neighbors at infinite degree, subject to
the ambient numerical bound. All assigned degrees are exact. -/
structure Lifted (P : Type u) [Preorder P] (ρ : Cardinal.{u}) (U : Type u) where
  graph : BooleanSimpleGraph (PosetRO P) U
  val : U → Cardinal.{u}
  below : ∀ u, val u < ρ
  small : #U ≤ ρ
  bound : ∀ u, upperDegree (graph.bit u) (DeltaCount.Stage (val u)) = ⊤

def LiftUniversal {U : Type u} (L : Lifted P ρ U) (l : Levels ρ) : Prop :=
  ∀ G : BooleanSimpleGraph B V, Capped l G →
    ∃ f : V → U → B, Functional f ∧
      (∀ x y z, x ≠ y → Disjoint (f x z) (f y z)) ∧
      (∀ x y a b, f x a ⊓ f y b ⊓ G.bit x y = f x a ⊓ f y b ⊓ L.graph.bit a b) ∧
      ∀ x a, f x a ≤ degreePart (G.bit x) (L.val a)

#print axioms Placed
#print axioms LiftUniversal
end MixedBV
end
