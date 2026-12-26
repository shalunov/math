import HostBase
import Decoder
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace IU179
universe u
open Cardinal Topology TopologicalSpace
variable {κ θ : Cardinal.{u}} {I : Type u} (H : I → Type u)
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

/-- One collection of tests and one collection of rows suffice for every guest. -/
theorem hostTables (hκ : ℵ₀ ≤ κ) (hω : κ ^ ℵ₀ = κ) (hθ : ℵ₀ ≤ θ)
    (missing : MissingFaces κ θ) (hI : #I < 2 ^ κ) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    ∃ T : Tables.{u}, #T.Coord ≤ θ ∧ Nonempty T.Coord ∧
      ∀ {E : Type u} [NormedAddCommGroup E] {p : ℝ}, 2 < p →
        ∀ v : T.Coord → E, Records T p v → ∀ i, Omits (H i) E := by
  let B := fun i => (hasTests hω (hW i) (hH i)).some
  obtain ⟨T,hT,hne,hb⟩ := blockedTables hκ hω missing hI B
  exact ⟨T,T.card hθ hT,hne,fun hp _ hv => blocksEmbedding hb hp hv⟩

end IU179
#print axioms IU179.hostTables
