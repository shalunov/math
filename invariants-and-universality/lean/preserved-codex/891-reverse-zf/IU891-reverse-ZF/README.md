# §8.9.1 · Reverse interpretation of ZF

The new endpoint is IU891.ReverseZF.zf in IU891ReverseZF.lean. For every
IU823FO.Model M, structureOf M interprets the published Internal884.lang
on M.obj, and zf M inhabits the full Internal884.ZF for this structure.
Both definitions can be selected locally. Neither installs a global instance.

* IU891MembershipSyntax.lean translates Mathlib bounded formulas using
  variable-only terms, the sole binary membership relation and structural
  recursion. Theorem compile_iff handles arbitrary bound contexts. The
  fresh final Fin.snoc coordinate reads the head of the pushed stack.
* IU891SchemaCode.lean numbers only occurring free parameters in syntax
  order after removing duplicates. The table defaults to M.empty past
  its end. The Unit slot is zero. Bool false and true use slots one and
  zero, respectively, so the response is pushed after the argument.
* IU891ReverseZF.lean consumes the original first-order witnesses for
  Separation and Replacement. It derives the required uniqueness clause,
  identifies successor by extensionality, and uses least inductivity of
  M.omega. The readbacks mem_eq, empty_eq, pair_eq, join_eq, power_eq,
  omega_eq and succ_eq hold definitionally.
* IU891ReverseZFAudit.lean checks all 33 new names and reports their
  transitive axioms. The only reported axioms are propext,
  Classical.choice and Quot.sound. The choice here is external to M.

This package covers the reverse ZF interpretation only. It leaves game
and strategy transport, fair tape and completed-null comparison, and
array transport open. It makes no round-trip assertion for the other
fields of IU823FO.Model and leaves CategoryInRandom unresolved.

## Inputs and checks

Use the unchanged project manifests in pins and stock Lean 4.35.0 at
eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The input marks are retained
for provenance. Mathlib is pinned to
56a005855ea17e0b0958f73ec801ae140b0a1679.
The non-Mathlib public paths in evidence/import-order.tsv are relative
to shalunov/math. The Mathlib path is relative to leanprover-community/mathlib4.
Public sources are pinned by revision, Git blob and SHA-256. They are
not duplicated here. The original CohenModel and IU823Sem objects were
reused. IU884Internal was built from its unchanged pinned source against
Mathlib.ModelTheory.Definability. The footprint of the opposite conversion
IU884Model is limited to reference-only.tsv.

Build the imports in evidence/import-order.tsv, then the four modules in
evidence/source-order.tsv in row order. Put their object directories and
the pinned Mathlib package object directories on LEAN_PATH. The raw
compiler command and hashes for each new module are in receipts/*.strict.
The separate receipts/*.kernel record leanchecker -v for each new module.
The audit's strict receipt contains the original signatures and axiom
reports, summarized in evidence/axioms.tsv.

The module-order table follows the actual binary import graph rooted at
IU891ReverseZFAudit. It records dependencies before importers, with repeated
direct edges coalesced. The stock distribution supplies 1592 modules. The
pinned Mathlib packages supply 925. The rest are three public providers
and the four new modules. Git blobs are given for all non-stock modules.

The optional gates-import.strict records a simultaneous import check on
the retained IU891Gates object and the new endpoint. IU891Gates is not
a dependency of the new proof or audit. Its existing object and source
were left unchanged. No archived proof was recovered or replayed.
