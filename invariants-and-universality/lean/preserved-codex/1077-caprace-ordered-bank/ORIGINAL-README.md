# §10.7.7 · Ordered stem banks and the original side pairing

The endpoint is [IU1077BankPairing](src/IU1077BankPairing.lean). All mathematical names below are relative to `IU1077.Cap.Development.Incidence.Sewing.Pattern`. For every original `D : Pattern P`, theorem `D.ordered_pairing` combines noncrossing of each of two matchings, the exact survivor addresses, and the original pairing on these addresses. No path existence or termination hypothesis is required.

## Indexed occurrences

The common vertex set is `D.Occ = Fin D.ports.length`. [Offsets](src/IU1077BankOffsets.lean) and [Positions](src/IU1077BankPositions.lean) use the actual prefix of the indexed face list. If the prefix has contour length b and this face has stem length m, the absolute positions of the two ends of the bank chord at index t are

* front position b + t
* rendered rear position b + m + 3 + (m − 1 − t)

The first reads the original front port and the second reads the mate of the corresponding rear port. Equal lengths follow from the common rooted stem. The proof checks membership at the same zip index. The rim positions are b + m + j for the three possible j. A perimeter address k goes to the position at offset boundary.length − 1 − k in the final reversed block. The map `site` uses the existing two summands of `D.Address`. Its reading equals `D.atSide` exactly.

[Chords](src/IU1077BankChords.lean) gives both directions of each bank step. Reading the stored entry at an occurrence gives the mate of the opposite rendered port. The original entry functionality and port distinctness force uniqueness. Within a face the rear order is reversed, so chords nest. Different face blocks occupy disjoint intervals. Thus no two bank chords alternate at strictly increasing indices. The raw matching uses the frozen `D.ports_noncrossing` directly.

[Survivors](src/IU1077BankSurvivors.lean) constructs `bankMate` as a partial involution. Its domain is precisely `StemOcc`. A position where it is undefined comes from a unique actual side address, and every such address gives a free position. The equivalence `siteEquiv` records both directions. Exhaustion uses the original full port values and the nodup proof on the ordered contour. No selection by equality of developed dart labels occurs.

## Alternating paths

[Colours](src/IU1077BankColours.lean) separates the raw and bank edges even if their two endpoints coincide. There is one raw neighbour at every occurrence and one bank neighbour exactly at the stems. Words are lists of pairs of a colour and an absolute destination. A `Chain` first follows a raw edge and then appends zero or more bank-raw pairs. Both kinds of steps reverse the original arrow. The bank step uses `Weld.parallel` at the specified zip entry and the mate on the reverse traversal.

[Termination](src/IU1077BankTermination.lean) restricts to the finite set of states reachable from a given free occurrence just after a raw edge. If no such state were free, every state would have a bank-raw successor. Reversing these two edges gives a unique predecessor wherever one exists. A choice of successors would therefore be injective and surjective on that finite set. The first raw neighbour has no predecessor, since the starting occurrence has no bank edge. This contradiction proves termination. Components consisting entirely of stem occurrences need not meet a survivor.

[Simple paths](src/IU1077BankSimple.lean) proves uniqueness of the complete history to any reached state by reversing the last pair of edges. This and the opposite readings exclude repeated occurrences, including the initial one. The edge count is strictly less than the port count. [Walks](src/IU1077BankWalk.lean) evaluates arbitrary words using the two separate colours. It proves both conversion directions between chains and walks with colour word raw followed by n bank-raw pairs. All internal destinations are stems.

[Pairing](src/IU1077BankPairing.lean) proves that such a walk from the site of a to the site of b exists if and only if b equals `D.pair a`. The endpoint reading is the reverse of the initial arrow. The frozen `D.pair_read` and `D.atSide_injective` identify the exact address. The stronger `pair_certificate` gives a unique coloured word, length 2n + 1, with the simplicity, bound and internal stem properties above. The theorem `from_survivor` starts directly from a free occurrence.

## Scope and verification

This is ordered occurrence and side-pair evidence only. It gives no claim about planarity after the Bank or Tie.first identifications, planar disks, Euler accounting, reduced van Kampen disks, CAT geometry, word hyperbolicity, downstairs lifts, the Monster or the complete printed corollary.

The immediate import is the unchanged IU1077RawTree, Git blob `9197022ca1db3fc141f04dcda8c0b56009325ad6`, in source tree `a943e59dc7aa2f90e70a5ad8408532571a2879a0`. The preceding trace tree is `26b19eb483c50838010347936ac2b6745722be99` with IU1077IncidenceFilling Git blob `4966abc0b3574b56eb46c68aa3d2ac75973ea1b6`. The [raw checkpoint identities](raw-inputs.tsv) and [input inventory](receipts/inputs.tsv) record the pins and prior module orders. All 157 cached input objects matched before the build. This inventory includes predecessor audits, while the actual imports select the closure. The older recorded public pins are `a78c92b631aa1f9c1217613cae637a3d86ab2129` for the historical providers, `37ddd0df37676cfea7529da6c0d6d791e6c90bad` for geometry-delta and `8d61cdbc8a3de4867c00d51b5da6a78f52fb8141` for seed tree `58e970bbb07cf86b63d464cc0ffc534001a5f3a7`. The [toolchain](toolchain.txt) is Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The new source tree is `93303f5be831315aba7d200b7dada70b03119486` under Git's 100644 file convention. [Sources](sources.tsv) contains the content identities. [BankHeads](src/BankHeads.lean) and its [log](receipts/heads.log) record the initial head inspection. [Order](order) lists nine mathematical modules and one audit. [Checked records](receipts/checked.tsv) bind the sources and objects to their original trust-zero compile and independent named kernel receipts. [Audit1077Bank](src/Audit1077Bank.lean) prints 91 named theorem types and axiom reports, then checks 196 declarations for closed types and available values, safety, absence of new axiom declarations and transitive axiom use limited to propext, Classical.choice and Quot.sound across the new mathematical modules. See the [audit log](receipts/Audit1077Bank.compile) and [named audit kernel](receipts/Audit1077Bank.kernel).

The retained delta consists of SHA256SUMS and exactly its indexed files. Check the bytes and logs using `sha256sum -c SHA256SUMS` and `python3 verify-receipts.py` from this directory. These do not invoke Lean. In a separate clean copy with pinned binaries on PATH and only frozen inputs and Mathlib on LEAN_PATH, `bash verify.sh` builds just the new ordered modules and writes fresh transcripts in that copy.
