# Ground rank stages and Cohen quotient Collection/Replacement (scoped §16.4.10)

The original exact Cohen quotient and supplied filter are used throughout.
The first new file imports only published `CohenOrdinaryFilterTruth16410`,
source Git blob 8065ffc0db4b1c3f2c8d854ed3b15834eec08692 at immutable commit
5eab65099cd631faff72139be91106ba748b8556. The second imports the first.
`WeightSize16410` is an unchanged transitive donor for true ordinal
comparison. The new modules do not import the separate Power Set,
Foundation, generic-object or Infinity supplements. Lean 4.35.0, Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.

- GroundRankStages16410: each internal ordinal bounds a genuine set of
  codes for actual internally transitive interpretations of relations on
  subsets of the ordinal. The same code has one root: use ground
  Foundation on the definable set of disagreements, not external
  well-foundedness or a collapse postulate. Bounded ground powersets
  and Replacement collect the roots. The stages cover every ground
  object by the existing ground TransitiveCover and internal Choice.
- CohenQuotientReplacement16410: for a formula and all true
  child-name/condition pairs, choose the least internal stage in
  which a witness forcing the formula at that same condition exists.
  Ground Separation and Foundation implement the minimum; ground
  Replacement and Union collect the stage sets without externally
  choosing any of their witnessing names. The actual forcing predicate
  is encoded by the existing uniform dCodeForces.
- The fixed-filter Collection theorem covers every member which has a
  witness; every member of the collected set is a genuine witness for
  a source member. The original functional Replacement field holds
  for every formula and parameter assignment, with both directions
  of the exact image equivalence. No new filter, quotient ZFC,
  external bound, or artificial valuation is assumed.

Only the existing independent ground TransitiveCover is required.
Full quotient Choice and model/Val realization, cardinal presentation,
SIN and omission remain outside this scope. No numbered credit.

Both actual strict Lean commands (-j1 --trust=0 -DwarningAsError=true)
and both separately named leanchecker -v commands exited 0. All eleven
recorded endpoint reports use only propext, Classical.choice, Quot.sound.
See the adjacent exact source-bound order and receipt files.
