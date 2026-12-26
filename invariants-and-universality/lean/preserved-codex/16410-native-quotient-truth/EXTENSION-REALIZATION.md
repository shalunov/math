# Exact original ExtensionRealization (scoped §16.4.10)

The original same-filter concrete Cohen quotient is unchanged. The
previous checked cardinal wave has cardinal-source-order.tsv SHA
3dee619c20ac6e1e75998506778adf5bbdfbd22ad4a5f8ae74f41318a0c6765c.
Earlier Choice and valuation providers remain unchanged.

The original checked ground transitive-hull proof is public
GroundClosure.lean, Git 0707770a2031a23667054c7e45af18540440b6ba
under preserved-codex/16412-model-trace/src. Its old loaded trace chain
was unavailable (including Mathlib Cofinality.Club). The new
GroundTransitiveCover module is the narrow ground-typed port of that
internal finite-run/Replacement proof, rebound to the already checked
ground language without mounting the unrelated trace/forcing closure.
The original proof and dependency files are unchanged.

The original nominal extension receiver is Preservation16410.lean,
Git de05228eecd6285f5010f8b234944cbabefa23d2 under
preserved-codex/16410-model/src at 21c39a0a8d469082f15e25b3b5eb7231ad40aac5.
Its 13 exact small source dependencies were loaded once unchanged in
dependency order as recorded in extension-realization-source-order.tsv.
The unchanged strict Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 remained in use.

- ground_transitive_cover: every ground object lies in an actual
  internally transitive ground set, without external well-foundedness.
- concrete_extension_realization: exact original ExtensionRealization
  definition is inhabited, with no TransitiveCover premise.
- concrete_generated_pairs and concrete_forcing_construction:
  exact original downstream nominal interfaces by reuse.
- concrete_same_filter_preserved_continuum: over the original countable
  GCH ground and supplied original generic, the same pair has the
  exact ordinary relation names, printed cardinal/cofinality
  preservation package, and continuum equal to the fixed K.

The printed forcing/extension portion is now complete. Relative GCH
preparation starting just from ConZFC, internal SIN/metric inputs and
internal CentralOmission are not claimed here, nor the whole numbered
result. Both actual strict builds and independent named kernel
replays exited 0. Six exact named reports, all and only propext,
Classical.choice, Quot.sound.
