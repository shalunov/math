# §8.8.2 · The carrier, the game ultrafilter and category

**Scoped result.** The theorem for all random products remains open.
There is no declaration named printed_common_strict_upper_bound_8_8_2.
IU882.strict_martin_category proves that one internal ultrafilter on D
strictly dominates Martin and every category translation simultaneously.
The theorem quantifies over the original arbitrary IU823FO.Model and
assumes only its AD. Each direction of RK reducibility is about total
internal graphs and every internal event. No standardness or external
countability is assumed.

## Proof map

* IU882.Direct.coded_carrier constructs a continuous reduction whose
  input classes are E₀ and whose output classes are degrees. It constructs
  a real code and graph, the injection on the quotient and an inverse
  extended by the class of the blank real. This proves the instance of
  HKL needed here directly. A successful finite computation uses a bounded
  prefix of its oracle. For the two alternatives in block i, diagonalize
  against all programs up to i and all pairs of earlier prefixes. Choosing
  opposite alternatives then rules out the corresponding computation,
  independently of later blocks. Mutual reducibility forces eventual
  agreement. This construction makes no cone avoidance assertion.
* IU882.Ray.above_martin proves the substance of CJMST Theorem 1.8,
  including a continuous identity lift for the projection. It plays
  finite tagged blocks, with a reversible code for transitions between
  adjacent labels. The shared schedule realizes three strategies on one
  side in three views of the same tail. The three runs have the same
  normalized transitions there. Their common E₀ class proves the finite
  intersection and decision laws for the game. The other player can
  write the indexed bits of an arbitrary real into the play. Internal
  computation recovers those bits from the transition code and the
  initial symbol. Thus every positive event has cofinal degree image.
  The internal cone law gives exactly the Martin pushforward.
* IU882.Baire.category_fubini constructs the internal category ultrafilter
  on Q. Dense open requirements support an arbitrary strategy on a tail.
  The Banach–Mazur argument uses actual internal histories. The two
  sections of the interleaved code yield commutation for every internal
  binary relation.
* IU882.uniform_extension constructs both fixed factors and the carrier
  map before considering any third law. For any third ultrafilter on Q
  the resulting U also strictly dominates every self-commuting quotient
  of that factor. Taking category again yields the unconditional
  strict_martin_category result. The two nonreduction arguments use the
  earlier checked category obstruction and Martin asymmetry.
* IU882.Fair.boundary proves Common or one of two concrete failures of
  the specified fair cover tests. It assumes only internal AD.
  IU882.Fair.Undecided is an internal subset of Q for which neither it
  nor its complement pulls back to a conull event. IU882.Fair.Conflict
  is a single internal relation that is iteratively conull in one order
  and whose complement is iteratively conull in the reverse order.
  An empty triple intersection of conull events already produces such a
  conflict. This eliminates a separate filter-closure hypothesis.
  Ruling out Undecided is the first outstanding proof, and ruling out
  Conflict remains necessary on this route. Under their negations the
  checked construction applies to every translated random list, including
  the empty list and the entire internal omega. No numerical or Borel
  restriction on events has been added.
* IU882.Fair.code_iff and budget_iff prove both directions between the
  original subset tests and canonical binary-word capacity at each depth.
  Capacity unfolds to the single-index form of IU821FO.Small. These proofs
  use the declaration-only J821Statement import. They do not claim the
  measure dichotomy, compact approximation, or the product theorem.

## Verification and source inventory

The archive root contains the earlier manifests and receipts in their
original relative layout. The new material is in hk/. The full public
source closure is identified by hk/public-pins.tsv, in import order.
The 46 previously compiled imports were used as-is. The older audit is
documented separately and is not a dependency. The one new public
declaration file is also included under hk/declarations/.
No nonpublic dependency or serialized Lean object is required by the
source package. Each public path is relative to shalunov/math at the
revision in that row. A Git blob and a SHA-256 digest identify each file.
See hk/provenance.txt for the manuscript, coverage and compiler pins.

hk/sources.tsv lists every new source, direct imports and byte hashes.
hk/modules.txt is the strict check order. For every module there are
separate compiler and named stock leanchecker logs under hk/receipts/.
The original commands are in hk/verify.sh. The script is a record for
the original warm layout. It checks the exact object hashes from that
layout. A fresh installation may serialize different object bytes.
hk/heads.tsv indexes all 218 new theorems. The declaration checks,
explicit type ascriptions, and axiom output are in the strict log for
IU882CarrierAudit. The kernel log for each production module records
its own independent named replay. The only axioms reported are subsets
of propext, Classical.choice and Quot.sound.

Check the entire extraction with sha256sum -c CONTENTS.sha256 from the
archive root. For an independent source check, use a separate writable
directory and put the public modules in the public-pins.tsv order on
LEAN_PATH. Use the exact compiler specified in lean-toolchain. Compile
the files in hk/src/ in modules.txt order with the flags in hk/verify.sh
and run leanchecker -v with each module's name. Preserve the original
receipts in this archive.
