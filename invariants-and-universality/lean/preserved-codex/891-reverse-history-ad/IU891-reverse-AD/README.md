# §8.9.1 · Internal natural-move determinacy on the same model

The endpoint IU891.ReverseAD.history_ad is in src/IU891ReverseAD.lean.
For each IU823FO.Model M and IU823FO.AD M it yields Internal884.AD on
M.obj with exactly IU891.ReverseZF.structureOf M and IU891.ReverseZF.zf M.
See the last explicit signature in receipts/IU891ReverseADAudit.strict.

## Construction

* IU891HistoryGraphs reads a full internal graph on the original omega.
  It identifies a finite MapOn with its exact native segment. The reader
  returns the model's zero at and beyond the cutoff, and its even and
  odd subsequences each have internal graphs.
* IU891Turn separates an alternating set on the model's omega. A definable
  induction in each possible witness excludes the odd turns.
* IU891HistoryRows gives the actual set bounds, definability of the tagged
  native key, and a strategy graph by separation. Segment length uniqueness
  makes the resulting graph functional on all histories.
* IU891InterleavedPayoff separates pairs of valid graph codes whose precise
  dealt graph lies in the supplied payoff. It checks the native typing,
  the payoff equivalence for every representative, and literal graph
  recovery after splitting a given play. Separation works for arbitrary
  payoff sets by testing only dealt plays. This includes every typed payoff
  required by the statement.
* IU891HistoryKey proves extension independence by history_exact, using
  precisely the earlier rounds and, on the second turn, the first move
  of the current round. The converse uses the public past lemma. The
  unused parity gets zero. Every cutoff is an internal natural number.
* IU891ReverseAD obtains obedience from Follows at the actual internal
  segments of a given full play and transports either winning branch.
  No choice of external plays, new determinacy postulate, or model-record
  identification is used.
* IU891ReverseADAudit records signatures and transitive axioms for all 48
  new definitions and theorems. The only reported axioms are propext,
  Classical.choice and Quot.sound.

This result ends at the reverse game interpretation. Fair tape,
completed-null and array transport remain open for CategoryInRandom.
There is no full §8.9.1 claim.

## Dependency and receipt guide

Stock Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 were used. The unchanged project
manifests are under pins. The SHA256SUMS file covers the package members.

Use evidence/import-order.tsv for the pinned providers, followed by
evidence/source-order.tsv for the new modules in row order. Public paths
are relative to shalunov/math, with the Mathlib row relative to
leanprover-community/mathlib4. The three retained ReverseZF source rows
use paths relative to the separately preserved reverse ZF archive with
SHA-256 2cdf4fc433b81a3747cd6bee8cdd48d7da4ca585fa7e77223b18178a378b0b88.
Their source blobs and source and object hashes were checked locally.
No previously preserved source is duplicated here.

The actual binary import graph is listed in evidence/module-order.tsv in
dependency order, with duplicate direct edges coalesced. It covers 2379
stock modules, 925 pinned package modules, 24 retained public inputs, the
three retained ReverseZF modules, five public dependencies built from
unchanged source in this workspace, and seven new modules including the
audit. The non-stock entries give source Git blobs. The public history
dependency is IU884Histories at 23e16ae793aa8b227dc36b84d41a2916153701fe,
blob c9a90f532e93b95ab22bac522e8161705bf3f84a.

The raw receipts/*.strict give compiler commands, source hashes, output
hashes and successful exits. The separate receipts/IU891*.kernel record
named leanchecker runs for each new module. The audit strict receipt
contains the raw axiom reports summarized by evidence/axioms.tsv.
The optional gates-import.strict checks simultaneous import with the
unchanged IU891Gates object. That module is outside the new proof closure.

The supplementary evidence/constant-uses.txt tests selected names for
membership in the transitive closure of ConstantInfo.getUsedConstantsAsSet
over compiled types and values from each indicated root. The endpoint
uses the generic interleaving and exact history iteration. The companion
key equivalence uses Bind.past and the companion paired-play equivalence
uses Bind.deals. None of those three roots depends on Bind.model or
Bind.history_AD.
