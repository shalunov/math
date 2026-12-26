# Actual Cohen generic object (scoped supplement to §16.4.10)

Sole direct import `CohenOrdinaryFilterTruth16410.lean`, exact blob
`8065ffc0db4b1c3f2c8d854ed3b15834eec08692` at public immutable commit
`5eab65099cd631faff72139be91106ba748b8556`, under the same project
`invariants-and-universality/lean/preserved-codex/16410-native-quotient-truth/`.
Its prior dependencies, Lean 4.35.0, and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 are unchanged. No dependence on
the separately produced Power Set or Foundation supplements.

- `generic_raw_name_exists`: exact unique ground name on a particular
  internal check chart and actual ground condition set. Existing chart
  uses ground Replacement. Ground Separation on the entry product
  yields exactly the pairs (check p,p), with no stray raw members.
- `actual_generic_raw_name` and `generic_raw_name_members`: form this
  name on an internal transitive hull of the genuine original Cohen
  poset, then realize it by the same supplied original filter.
- `cohen_generic_object_members`, `cohen_generic_object_ground_mem`,
  `cohen_generic_object_unique`, `cohen_generic_object_bounded`:
  full member characterization, reflection and preservation of the
  original filter on ground objects, same-quotient uniqueness, and
  inclusion in the ground check image of the actual poset.
- `cohen_quotient_generic_pair`: exact original GenericPair assembler
  for this quotient. The actual includeGround, injectivity, downward
  image, generic object, conditions, inhabited, weaker, directed and
  meets fields are proved. Full ZFC realization of the quotient,
  membership-preserving equivalence to that realization, and actual
  original internally coded Val generation remain independent inputs.

Only the existing ground `TransitiveCover` input is used for the
generic-object result. The external generic F is not assumed in the
ground model, and no new filter is chosen. This does not prove full
ExtensionRealization, SIN, central omission, or the numbered theorem.

Strict Lean exit 0 (-j1 --trust=0 -DwarningAsError=true), separate
named leanchecker -v CohenGenericObject16410 exit 0, and eight named
reports with exactly propext, Classical.choice, Quot.sound. See the
adjacent source-bound receipts and source order for exact bytes.
