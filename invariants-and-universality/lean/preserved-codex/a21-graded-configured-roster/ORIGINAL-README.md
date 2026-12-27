# Graded finite rosters on two configured book entries

Import GRRoster. All new declarations are in ToralAbC.Nested.Graded.
The combined result is configured_rosters at src/GRRoster.lean line 44.
The two configured entries are those of every Plan P with a lawful tail
book B and tolerances e. The theorem compares actual windows of their
letters to the indicated finite prefix projections.

## General interface

* GRPrefix uses a positive radix b and a bijection from the actual carrier
  X to Fin d → Fin b. Roster.classify is restriction to a prefix of length t.
  Roster.extend pads by zero. Level is the quotient of X by the kernel of
  the classifier. Roster.display identifies that quotient with Fin t → Fin b.
  Projection commutes with truncation. Truncation is onto, preserves identity,
  and composes for every bounded chain. The empty and terminal levels are
  included, even for d = 0.
* GRFiber gives Roster.fiberEquiv by reading the suffix and splicing it back.
  The count at t ≤ u ≤ d is b^(u−t). Roster.adjacent reads the last digit
  into Fin b and appends a free digit in the inverse direction.
* GRScale includes the physical row fiber at each prefix and Roster.Counts.
  The numerical example on Fin (Scale.rows n r) has r+1 slots, uses actual
  positional expansion, and has adjacent fiber size 2^(4*Scale.E n).
  GRChosen relates the two chosen entries to the numerical examples at
  (1,1) and (2,2) by digit-preserving equivalences. Roster.index_project and
  Roster.index_truncate record compatibility with the quotient maps.

## Word and book comparisons

* GRRows, GRRead and GRTransport use the fixed finCongr, oldCode and
  nextEquiv maps, product encodings, firstRow, and the existing reads₀,
  reads₁, decode_step and read_word. The second entry uses the supplied
  s, proof of its height, past and angle. No chart of the old rows is changed.
* GRBook transports rows and columns using first_entry and second_entry.
  book_first and book_next identify the actual letter values. path_odometer
  identifies the composed path read with the very same odometer word.
* GRWindows and GRClasses transfer the old central test, inherited product
  test and birth window from Sizes.Classes. GRPath and GRRoster give the
  corresponding statements directly on the actual Book.entry carriers.
  The product compares the first key and has P.B^2 rows per class. When
  the second observed node has length two the central window compares the
  first two keys through Sizes.q and has P.B rows per class. When it has
  length one, varying the third digit while fixing the first two changes
  the full word and leaves the inherited product class unchanged. Only
  the product test is asserted in that sibling case.

The arithmetic roster and its extra prefix levels carry no all-depth
symbolic interpretation. This component supplies no future substitution
Words, all-depth Q4/Q5/Q6, variable-history synchronization, separation,
mixing, conjugacy or numbered Appendix A.2.1 conclusion.

## Verification and provenance

All 48 earlier application modules came from retained local bytes. The
26 Nested modules are pinned to shalunov/math at
1202e0b7727c81a67ca4be2a1928f6b282210830, with predecessor index digest
954539eba9f23a5253a2e330a8a425f42387aca15ddbf9262b3d0937cb17045e.
The 12 smooth and 10 finite modules have the supplied publication pin
e2b1da130e2b93a155780124c37f78d1544f482e. public-providers.tsv gives the
corresponding pathspecs, Git blobs and byte identities. The stock pins
are Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The predecessor's 4522 source and 13470 object records are byte-identical
prefixes of the new manifests. Both frozen digest checks matched.

* checks/order and lengths.tsv identify the 12 new modules. The portable
  files include source.sha256, objects.sha256, frozen.sha256, pins.tsv,
  providers.tsv, provider-objects.tsv, modules-order and receipts.sha256.
* Compiler logs record trust zero and fatal warnings with no exceptions.
  Separate kernel logs record leanchecker replay of each new module.
  NamedReplay imports only Init and NTNNestedFamily at trust zero. It
  replays the 208 new declarations together and compares the 79 named
  theorem types and proof terms. No provider was recompiled or replayed.
* receipts/axioms.log and receipts/types.log record the axiom reports and
  actual interfaces. receipts/verification.log records the final checks.
  The verification inputs are in checks/ and env.sh.
* SHA256SUMS covers the portable files except itself. The retained binary
  directories dev/ and verified/ are outside that set. Verify the portable
  checkpoint from its directory with sha256sum -c SHA256SUMS.
