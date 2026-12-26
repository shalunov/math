# Section 3.1.1: one common omitted Cantor set on the ordinary Borel copy

[Printed first paragraph](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L54-L61). [`ordinary_ordinal_tests_and_common_omission`](src/IU311Omit.lean#L227-L238) constructs one Borel-liftable injection preserving all finite-meet shapes and one embedded Cantor set. For a countable family of countably ranged readable tests, the answers depend only on shape. The entire supplied countable family of Borel list maps omits the same Cantor set on that copy, including nullary maps.

This is the first-paragraph construction in the stated ordinary Borel reading. It does not derive least finite supports or the free-block conclusions or prove the internal AD theorem.

Build the [already-published ordinal readout chain](ORDERED-AND-ORDINAL-ADDENDA.md) first. The sole project import `IU311OrdinalReadout` checks against exact Git `f091625bc7f74fac275c64912adb0c33150b3d80` and same compiled object. [Source/object and exit bindings](receipts/omission-bindings.tsv) record original strict trust-zero compile, separate named kernel, and fresh type/axiom readback, all exit 0. The six named axiom checks use only the standard trio. No new replay was run at publication.
