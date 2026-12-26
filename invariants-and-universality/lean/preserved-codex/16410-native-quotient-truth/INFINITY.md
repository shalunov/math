# Infinity (scoped Cohen name-quotient supplement to §16.4.10)

Sole direct import `CohenOrdinaryFilterTruth16410.lean`, exact blob
8065ffc0db4b1c3f2c8d854ed3b15834eec08692 at public commit
5eab65099cd631faff72139be91106ba748b8556, in the same
`invariants-and-universality/lean/preserved-codex/16410-native-quotient-truth/`.
The unchanged transitive `InternalMaps16410` provides the ground successor
membership and internal omega predecessor lemmas. Lean 4.35.0, Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. No dependencies on the new
ground-generic-object, quotient Foundation, or quotient Power Set files.

- `cohen_check_empty_has_no_members` and `cohen_check_succ_members`:
  exact predecessor structure of the checked ground empty set and
  successor, including arbitrary quotient elements.
- `cohen_check_omega_is_inductive`: actual same-ground omega check image
  is an inductive quotient set.
- `cohen_check_omega_least`: every inductive set of the full quotient
  contains this check image. Ground Separation and Foundation produce
  one actual dense set selecting either no possible omitted check point
  or a forced omitted point with no possible omitted predecessor.
  The same actual generic meets that set, and the second branch
  contradicts its inductive set without rerolling the filter.
- `cohen_infinity_sentence` and `cohen_least_infinity_sentence`:
  ordinary closed Infinity and the stronger least-inductive formula in
  the original first-order membership syntax and actual supplied filter.

Only the pre-existing independent ground TransitiveCover is an input.
No transitive or externally well-founded ground, external natural number
enumeration, or assumed quotient ZFC. This does not establish other
remaining ZFC fields or the whole ExtensionRealization/numbered theorem.

Strict Lean command -j1 --trust=0 -DwarningAsError=true exit 0;
independent named leanchecker -v CohenQuotientInfinity16410 exit 0;
seven exact reports, each propext, Classical.choice, Quot.sound only.
