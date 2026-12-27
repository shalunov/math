# Ordered matching §8.9.1 · Native budget to outer nullity

Manuscript inv:t:mixed, Source/InvariantChoice.tex lines 1369–1378 and
1454–1504 at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

## Scope

IU891.Timed.native_outer_null proves the first transfer requested in
the preceding timed-obstruction receipts/coimport-client.strict. For each
IU823FO.Model M, each actual IU822Internal.fairCoin μ and every internal
subset b of IU862.Native.Bridge.bits M, native IU881.Fair avoidance of b
under encode implies IU.SmallTests.OuterNull μ b (bits M) M.omega.
The proof uses the retained local IU891.Timed.structureOf M. Neither AD
nor measurability of b is required. The audit checks the original type
with the unused AD argument as well.

IU891.Timed.random_step applies that implication and the retained
random_miss lemma on the passed set. It proves the original Step for
any accepted random prefix under the specified fairCoin schedule.

The converse NullBorel-to-native-Fair conversion, the remaining
RandomInCategory client and the whole numbered theorem remain outside
this result.

## Argument

* Cell decodes the binary graph and reads its initial set of one bits.
  Each word labels a genuine graph cylinder, with the bound supplied by
  cylinder_mass. Distinct words have disjoint fibers.
* Count extends an internal injection from a counting ordinal as each
  fresh word is adjoined. Composition with the budget injection and the
  word coding map bounds that ordinal by the cardinality of level m.
* Cuts reads back addition and multiplication on the same membership
  carrier for rational cut sums and order. It uses the model inequality
  k < 2^k for the final denominator comparison.
* Level applies internal word induction to a definable invariant with
  a fixed Borel family, a counting injection and an additive mass bound.
  At depth k+m the union has mass at most 2^(-k).
* Union builds the increasing sequence as one graph over M.omega,
  applies continuity and covers every native hit by padding its length.
  All indexing and induction include nonstandard model naturals.
* OuterNull supplies the two scoped endpoints. Audit checks the named
  declarations and displays the fully explicit endpoint signatures.

## Verification and input identity

The new source order is evidence/source-order.tsv. It includes Git blobs
and SHA-256 digests for all seven Lean files, their objects and original
receipts. Each source was compiled with stock Lean 4.35.0, trust zero
and warnings as errors. Each object passed its own named leanchecker -v.
See receipts/<module>.strict and receipts/<module>.kernel. The raw
signatures and axiom results are in receipts/IU891BudgetAudit.strict.
The 35 named declarations are indexed in evidence/axioms.tsv. Their
only axioms are propext, Classical.choice and Quot.sound. The recursive
constant checks for both endpoints are in evidence/constant-uses.txt.
The prior co-import check is recorded in receipts/coimport-budget.strict.

The actual topological closure in evidence/module-order.tsv has 3,849
modules, comprising 2,379 stock Lean modules, 925 Mathlib package-set
modules, 522 retained public project providers, 16 retained timed
modules and seven new modules including the audit. The package pins
and manuscript marks are in pins. The Mathlib commit is
56a005855ea17e0b0958f73ec801ae140b0a1679.

evidence/import-order.tsv pins the 522 shalunov/math providers, the
Mathlib.ModelTheory.Definability entry and the 16 timed modules by
revision or archive digest, path, Git blob, source and object hashes.
The timed rows refer to the existing IU891-timed-obstruction.tar.gz,
SHA-256 7ba12557a5116c61e81761bbeed22bd14d9f90614ba1f924fd9cb476a375f7f1.
The prior_strict_sha256 field is populated where the timed records
provide it. The inherited IU823Scope option belongs only to that
provider. No prior sources or binary objects are bundled. SHA256SUMS
covers every other member of this archive.
