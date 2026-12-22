# Upstream provenance and exact edits

All four files beginning with Tau are Apache-2.0 adapted source from the
Tau Ceti contributors at TauCetiProject/TauCeti commit
205ff033d96894445680797044cd2d741c4fcc4e. The original copyright notice is
retained. LICENSE-TauCeti is the exact upstream LICENSE (Git blob
8dada3edaf50dbc082c9a125058f25def75e625a). This original project pins
Lean 4.38.0-rc2 and Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0;
the backport builds at stock Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679, with the existing narrow cache.

- TauWord.lean extracts the finite-prefix operations, needed word cylinder
  lemmas and finite simultaneous rectangle refinement from
  TauCeti/Topology/Instances/CantorSpace.lean, blob
  87d5639c99a997d33b83de38fc5102d2a0eef66d. The direct coordinate definition
  replaces the Stream append dependency; the stock prefix/cylinder API
  and the finite refinement arguments are preserved.
- TauRelations.lean extracts the germ definition and finite/eventual
  equivalences from TauCeti/SetTheory/Descriptive/EZero.lean, blob
  3601c62aaafbf33cebbca7cd945e8978d25222c5; the oriented generator and its
  exact membership from HJGraph.lean, blob
  400041c4fd87e446b97c7dc531125a5a84afb554; and the odometer proof from
  Odometer.lean, blob bf50b707dd87396403ea9868ca4abf93f97220af.
  The stock reflexive-transitive-to-equivalence closure lemma has a
  different namespace and implicit relation argument.
- TauMeagre.lean adapts the complete constructive proof file
  TauCeti/SetTheory/Descriptive/MeagreReduction.lean, blob
  6258deb42d43395df558e49ca66a2d12a7cb92bf. The stage/step extensions,
  common-tail agreement, odometer stitching, and dense-open fusion
  proof are preserved. Stock getElem? and eventual equality in a
  word cylinder replace the missing GetD and LocallyConstant imports.
- TauKU.lean adapts TauCeti/Topology/Baire/KuratowskiUlam.lean, blob
  051962523207bd11db1346bd08e8fcdfcaf8a20c. Explicit public exposure
  permits local kernel replay. Preserve the upstream attribution of
  parts of the proof to Felix Weilacher's Mathlib PR #17368.

No proof from these files is assumed as an axiom or imported as a sorry
statement. Upstream primary link:
https://github.com/TauCetiProject/TauCeti/tree/205ff033d96894445680797044cd2d741c4fcc4e/TauCeti
