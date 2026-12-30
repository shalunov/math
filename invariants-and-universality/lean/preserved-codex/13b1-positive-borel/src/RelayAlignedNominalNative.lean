import RelayAlignedCountableNative
import RelayAlignedConstantsNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Raw readings of an edge in the original play. The two stages A,U
and the arrow e are those already in the play. There is no reference
to a selected mount, comparison graph, copied chart or branch. -/
structure NominalShortEdge (M : ZFCModel.{0})
    (κ ℓ A j I K Z V E₁ E₂ G W q U e : M.obj) : Prop where
  labels : ∀ s, M.mem s I ↔ DistinctFiniteSeed M ℓ s
  tuples : ∀ z, M.mem z K ↔ ∃ n, M.mem n M.omega ∧ M.Map z n κ
  sourcePairs : M.Product K K Z
  targetPairs : M.Product I I V
  table : M.Map E₁ (M.power K) (M.power I)
  read₁ : ∀ C z, M.sub C K → (M.mem z (M.app E₁ C) ↔ M.mem z I ∧ M.mem z (M.app j C))
  table₂ : M.Map E₂ (M.power Z) (M.power V)
  read₂ : ∀ C z, M.sub C Z → (M.mem z (M.app E₂ C) ↔ M.mem z V ∧ M.mem z (M.app j C))
  partials : ∀ g, M.mem g G ↔ ∃ C, PartialFunctionOn M K A g C
  reps : ∀ w, M.mem w W ↔ ShortRepresentative M K A G E₁ I w
  map : M.Map q W U
  onto : M.Onto q W U
  membership : ∀ w z, M.mem w W → M.mem z W →
    (ShortExtenderRead M E₂ w z false ↔ M.mem (M.app q w) (M.app q z))
  diagonal : ∀ x y, M.atPair e x y →
    ∃ s g, M.mem s I ∧ SeedConstant M K A g x ∧ M.atPair q (M.ordered g s) y

/-- Both rosters may have been built independently. The stock
specifications and reads of the two extender tables force agreement. -/
theorem actual_aligned_tables
    {X H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V E₁ E₂ G W q
      I' K' Z' V' E₁' E₂' G' W' q' U e : M.obj}
    (o : SelectedOriginal M X H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier M X κ A I D S Q B T f j K Z V E₁ E₂ G W q)
    (a : NominalShortEdge M κ ℓ A j I' K' Z' V' E₁' E₂' G' W' q' U e) :
    I = I' ∧ K = K' ∧ Z = Z' ∧ V = V' ∧ E₁ = E₁' ∧ E₂ = E₂' ∧ G = G' ∧ W = W' := by
  have ie := M.laws.ext _ _ fun s => (o.seeds.coordinates.members s).trans (a.labels s).symm
  have ke := M.laws.ext _ _ fun z => (c.tuples z).trans (a.tuples z).symm
  subst I' K'
  have ze := M.laws.ext _ _ fun z => (c.sourcePairs z).trans (a.sourcePairs z).symm
  have ve := M.laws.ext _ _ fun z => (c.targetPairs z).trans (a.targetPairs z).symm
  subst Z' V'
  have e₁ := M.map_ext c.table a.table fun _ cs =>
    M.laws.ext _ _ fun z => (c.read₁ _ z ((M.laws.power_spec _ _).mp cs)).trans
      (a.read₁ _ z ((M.laws.power_spec _ _).mp cs)).symm
  have e₂ := M.map_ext c.table₂ a.table₂ fun _ cs =>
    M.laws.ext _ _ fun z => (c.read₂ _ z ((M.laws.power_spec _ _).mp cs)).trans
      (a.read₂ _ z ((M.laws.power_spec _ _).mp cs)).symm
  have ge := M.laws.ext _ _ fun g => (c.partials g).trans (a.partials g).symm
  subst E₁' G'
  exact ⟨rfl,rfl,rfl,rfl,rfl,e₂,rfl,M.laws.ext _ _ fun w => (c.reps w).trans (a.reps w).symm⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
