# Cohen name quotient: Foundation (scoped supplement to §16.4.10)

This is the same supplied ordinary Cohen filter and original name quotient.
The only direct dependency is `CohenOrdinaryFilterTruth16410.lean`, exact
blob `8065ffc0db4b1c3f2c8d854ed3b15834eec08692` at public commit
`5eab65099cd631faff72139be91106ba748b8556` under
`invariants-and-universality/lean/preserved-codex/16410-native-quotient-truth/`.
Its checked transitive closure and baseline Lean 4.35.0 / Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 are unchanged. No dependency on the
separately prepared quotient Power Set supplement.

- `read_raw_name_descends`: a raw name read descends through a literal
  Kuratowski pair and its first singleton; no axioms reported.
- `raw_name_minimal`: close one nonempty ground candidate set under the
  two actual intermediate points on three-step paths between candidates.
  An element given by ground Foundation cannot be an intermediate. This
  gives a minimal raw candidate without ambient well-foundedness.
- `foundation_refine`, `foundation_dense`: actual ground-coded dense set.
  A condition either rules out all possible members in the transitive
  name bound, or gives a member with no possible common predecessor
  at any refinement; all conditions are in the exact same Cohen poset.
- `cohen_quotient_foundation` and `cohen_quotient_foundation_of_ne_empty`:
  literal membership form and exact inequality-to-empty form.
- `cohen_foundation_sentence`: literal closed Foundation in the original
  Formula.holds for same ordinary input filter and its verified truth-ready view.

The semantic quotient endpoints use only the earlier independent
`TransitiveCover` ground input. This does not assume or prove external
well-foundedness, full quotient ZFC, the extension realization,
GCH/SIN/omission inputs, or the whole numbered theorem.

Actual strict Lean exit 0 (`-j1 --trust=0 -DwarningAsError=true`), separate
named `leanchecker -v CohenQuotientFoundation16410` exit 0. One report has
no axioms; six report exactly propext, Classical.choice, Quot.sound.
See the source-order rows and adjacent exact receipts for matched bytes.
