# Fixed cardinal constants and the actual Cohen quotient extension (scoped §16.4.10)

These sources retain the exact concrete quotient, membership relation,
ground check embedding and originally supplied ordinary filter from the
prior published valuation package and the checked Choice package.
Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 unchanged.

- CohenGroundCCC16410: makes the existing ground-only Cohen finite
  slice/CCC argument available before a completed GenericPair, avoiding
  the circular nominal prerequisite of the older public statement.
  The source antecedents are public CohenSlice16410 blob d94c75ac…,
  CohenCCC16410 d5298938…, and unchanged FiniteConditions16410 and its
  two additional public imports listed in cardinal-source-order.tsv.
  No original source was altered or republished.
- CohenCCCFibres16410: exact ordinary relation-name readout, and a
  coded no-clash dense test in the original supplied filter. Above the
  chosen condition, canonical ground representatives for distinct
  possible values are incompatible. The ground ccc applies to their
  actual coded antichain. The resulting ground relation covers all
  actual same-filter function values and has countable fibers; an
  actual extension surjection between checked sets yields the
  original ground cardinal bound. No quotient ZFC assumed here.
- CohenWeakOrdinals16410: omega is an actual cardinal under the
  already checked ordinary ZF fragment, using its actual least
  inductive set and internal finite removal. Actual ordinal
  comparability likewise predates any fixed-cardinal specification.
- CohenConcreteCardinals16410: preservation/reflection of checked
  infinite cardinals, all three exact nominal rho-cardinal fields
  (Next omega omegaOne, Next omegaOne omegaTwo, IsAleph omegaOne K),
  and the checked full Sets.ZFC and original GenericPair of the same
  concrete quotient. The final concrete_extension_from_cover supplies
  the exact ground, original-filter identity and ordinary relation-name
  telescope needed by the public ExtensionRealization receiver.

The independent TransitiveCover remains explicit; it is the ONLY
additional ground input for an already supplied genuine generic.
No external countability, ground GCH or full preservation hypothesis
is used to prove this conditional extension. The older separately
checked arbitrary-ground transitive-hull theorem is not presumed
co-mounted. GCHPreparation from ConZFC, and the SIN/omission/metric
branches remain outside this package. No whole numbered proof is
claimed. All four strict builds and four separately named kernel
replays exited 0; one report has no axioms and the other 19 exactly
propext, Classical.choice, Quot.sound.

Prerequisite current staged choice-source-order.tsv SHA
4ba2d314f0f8db98fd43e02f29531420229ce8f86ee6b67e0ec5a2011f2e4a40;
the only direct import from it is CohenQuotientZFConstants16410.
