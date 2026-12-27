import GroupUniversality

namespace FixedCardinal
open Cardinal Topology
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
universe u

/-- Hausdorff group with its actual topology. -/
structure TGroup where
  X : Type u
  [group : Group X]
  [top : TopologicalSpace X]
  [tg : IsTopologicalGroup X]
  [sep : T2Space X]

attribute [instance] TGroup.group TGroup.top TGroup.tg TGroup.sep

def TGroup.Abelian (G : TGroup) : Prop := ∀ x y : G.X, x * y = y * x

def TGroup.Receives (H G : TGroup.{u}) : Prop :=
  ∃ f : G.X →* H.X, IsEmbedding f

def Universal (C : TGroup.{u} → Prop) : Prop :=
  ∃ H, C H ∧ ∀ G, C G → H.Receives G

def metricClass (κ : Cardinal.{u}) (T : Set GroupIdentity) (G : TGroup.{u}) : Prop :=
  WeightBound G.X κ ∧ TopologicalSpace.MetrizableSpace G.X ∧ SatisfiesGroupIdentities G.X T

def abelianClass (κ : Cardinal.{u}) (G : TGroup.{u}) : Prop :=
  WeightBound G.X κ ∧ G.Abelian

def metricAbelianClass (κ : Cardinal.{u}) (G : TGroup.{u}) : Prop :=
  WeightBound G.X κ ∧ TopologicalSpace.MetrizableSpace G.X ∧ G.Abelian

def allMetricClass (κ : Cardinal.{u}) (G : TGroup.{u}) : Prop :=
  WeightBound G.X κ ∧ TopologicalSpace.MetrizableSpace G.X

def NontrivialVariety (T : Set GroupIdentity) : Prop :=
  ∃ (X : Type u) (_ : Group X), Nontrivial X ∧ SatisfiesGroupIdentities X T

def abelianLaw : Set GroupIdentity :=
  {⟨2, .mul (.letter 0) (.letter 1), .mul (.letter 1) (.letter 0)⟩}

theorem abelianLaw_iff (X : Type u) [Group X] :
    SatisfiesGroupIdentities X abelianLaw ↔ ∀ x y : X, x * y = y * x := by
  constructor
  · intro h x y
    exact h _ (Set.mem_singleton _) ![x,y]
  · rintro h w hw a
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact h (a 0) (a 1)

end FixedCardinal
