# Ordered matching §8.9.1 · Null Borel sets and native avoidance

The manuscript reference is inv:t:mixed, Source/InvariantChoice.tex
lines 1369–1378 and 1454–1504 at shalunov/math
6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

## Checked scope

IU891.Timed.null_borel_to_native proves the second client type in the
original timed-obstruction receipts/coimport-client.strict. It takes
an arbitrary IU823FO.Model M, IU823FO.AD M, a graph μ with
IU822Internal.fairCoin μ and an internal e with IU.SmallTests.NullBorel
on μ, e, IU862.Native.Bridge.bits M and M.omega. It proves IU881.Fair
avoidance of e under IU862.Native.Bridge.encode. The actual local
IU891.Timed.structureOf M and the same graph μ occur throughout.
The scope ends at this transfer. The mixed-prefix client and the whole
numbered theorem remain separate.

## Argument

* IU891NullGraph keeps the entry certificate of the coin_graph witness.
  The existing finite content, series, regularity, cylinder and
  normalization lemmas certify this graph as fair. Descent and
  native_fair_unique identify it with the supplied graph. Its empty
  value cut excludes a strict lower bound at zero and gives an internal
  open cover with the desired cap at each positive dyadic price.
* IU891NullCuts reads the §8.2.2 rational representatives as native
  cross products. ExactMass tests every internal numerator and every
  positive internal denominator.
* IU891NullSum applies FiniteContent.split at disjoint unions. For
  the strict lower inequality it takes a common gap from Q.gap and
  two low_threshold approximations. The two covers bound the errors
  by that gap, including when a summand is zero. The single cell uses
  graph_cell, power_value, mass_cylinder and FiniteContent.wt_below.
* IU891NullCount performs word_ind with a definable invariant on one
  fixed Borel family. It carries an internal graph bijecting the words
  to an ordinal j, and proves that the cut of their union at i/d is
  inhabited exactly when i times 2^n is strictly below j times d.
* IU891NullTags uses separation to collect all well-formed tags whose
  entire graph cylinder lies in the open set. It proves the open hit
  property and inclusion of each admitted level union.
* IU891NullBudget excludes the dyadic threshold in that level union.
  At n = k+m this bounds j by 2^m. Composing the ranking with the
  internal level embedding and subset-word decoder gives the required
  injection on every seen word.
* IU891NullAvoidance concludes the transfer. IU891NullAudit displays
  the explicit type and checks it against the original client signature.

## Evidence and immutable inputs

The seven production modules and audit have actual source, object,
compiler and kernel digests in evidence/source-order.tsv. The stock
Lean version is 4.35.0. Mathlib is pinned to
56a005855ea17e0b0958f73ec801ae140b0a1679. Original project manifests
and input marks are in pins. The compiler command uses --trust=0 and
-DwarningAsError=true. See receipts/<module>.strict and the separate
named leanchecker -v results in receipts/<module>.kernel. The original
co-import is in receipts/coimport-null.strict. The audit shows the
signatures and transitive axioms for all 39 declarations in
receipts/IU891NullAudit.strict and evidence/axioms.tsv. Only propext,
Classical.choice and Quot.sound occur. The endpoint dependency trace
in evidence/constant-uses.txt records the exact counting and canonical
graph lemmas, and excludes sorryAx and both small-test arms.

evidence/module-order.tsv records 3,870 modules through the audit,
with direct imports read from the installed objects. This includes
2,379 stock modules, 925 Mathlib package-set modules, 522 retained
public providers, 20 freshly checked public §8.6.2 providers,
12 retained timed providers, four retained budget modules and eight
new modules. Six additional dependencies are marked coimport-only.

evidence/import-order.tsv records project paths relative to
shalunov/math with immutable revisions, Git blobs, source and object
hashes. The retained timed sources are bound to the supplied revision
e5bbc73f0eb966afc8b8aaa679167be807395871 and the verified original
timed archive SHA-256
7ba12557a5116c61e81761bbeed22bd14d9f90614ba1f924fd9cb476a375f7f1.
The retained budget rows refer to IU891-budget-outer-null.tar.gz,
SHA-256 ca98c431a06ae46c3ce0fdd9b020bc539868881c7895a64f21e6059d0f08b0c4.
The inherited IU823Scope option belongs only to that provider.
New compiler and kernel receipts for the 20 fresh public imports are
included. Earlier proof sources, other archives and build objects are
excluded. SHA256SUMS covers all members except the checksum file itself.
