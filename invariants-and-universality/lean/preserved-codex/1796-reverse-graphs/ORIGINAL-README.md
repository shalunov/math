# §17.9.6 · Recovering names from ordinary graphs

This addition concerns a bounded reverse step for the [printed corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5803-L5842). The namespace is IU1796.ReverseGraphs.

## Checked statements

[GraphRecovery1796](src/GraphRecovery1796.lean) starts with the actual Link on the original cube filter H and generic G. For any fixed ordinal, graph_list takes an ordinary graph in extension H with Edges on ordinalKey. Transitivity applied to a Kuratowski pair gives internality of the value. Chart.range provides the owned graph name and value names. The ordinal membership test, key distinctness and extensional equality establish WordHost.OrdList, including uniqueness for every owned candidate. Theorem graph_readback uses WordHost.ChangeKeys and Access to obtain another owned name for Raw.read. It proves both equality and membership on every owned test point. The ordinal and Raw.label names are kept separate. Theorem graph_closure supplies all closure witnesses on a club.

[DenseGraph1796](src/DenseGraph1796.lean) proves **reverse_graphs** on a club of hulls, for every H, G and linked interpretation on those hulls. Trace M (Color K) is definitionally Trace M K.ord.ToType. The two conclusions are independent.

1. Given owned raw names, an embedding of the dense subgroup, an onto enumeration of that subgroup and its ordinary enumeration graph in extension H, there is an owned L satisfying Reads and the original GroupDiagram.ReadsDense.
2. Given owned raw names and an ordinary neighborhood graph U on the same axis, there is an owned B satisfying Reads. Membership of raw x in Raw.read B at i is equivalent to membership of the evaluated point in the ordinary value at i. Theorem neighborhood_graph also states the equivalence directly in terms of pairs in U. No prior names for the neighborhood values are needed.

[DenseReceiver1796](src/DenseReceiver1796.lean) proves **same_filter_readback**. In addition to the data above, the ambient group is Hausdorff and topological, its evaluated raw points are distinct up to set equivalence, the ordinary neighborhood traces form a basis at one, and an ordinary product graph is supplied with its Edges. The theorem recovers the product name, constructs GroupDiagram.ReadsGroup and GroupDiagram.ReadsDense and applies the existing GroupDiagram.readback. The resulting Data has the input enumeration and the inverse images of the input basis, and the dense and ambient groups satisfy the same identities.

Producing the small dense subgroup, its enumeration graph and the required basis data for arbitrary eligible hosts remains open. This addition makes no completion, Banach, relative consistency or full §17.9.6 claim.

## Evidence

The four new files total 15,601 bytes, including the 2,106-byte [audit](src/AuditReverse1796.lean). The direct dependency chain starts with retained OrdinalAxis1796, then GraphRecovery1796, DenseGraph1796, DenseReceiver1796 and AuditReverse1796. The [audit log](logs/AuditReverse1796.log) gives the exact elaborated statements of reverse_graphs on lines 112–150 and same_filter_readback on lines 168–222. Lines 223–237 give the trust level and declaration audit.

* [Compiler and independent kernel receipts](receipts/checks.tsv) give the exact source, object and raw log digests. The [axiom results](receipts/axioms.tsv) cover ten named theorems. [All new declarations](receipts/declarations.tsv) include one generated auxiliary declaration.
* [New sources](manifest/new-source.tsv) and [project import order](manifest/replay-order.tsv) record source and object identities and explicit imports. Each older module uses the original provider. The [input references](manifest/input-references.tsv) bind the retained manifests. The [external table](manifest/external.tsv) identifies the pinned external sources and objects.
* [Observed imported objects](manifest/imported-objects.tsv) records the 4,474 entries of the audit environment, including implicit imports as reported by Lean. The final audit module is listed in the project import order. Only the three new proof files and their new audit were compiled and replayed.
* SHA256SUMS binds the normal source files, original logs, receipts, manifests and local scripts. Binary object files are identified in the manifests. The proof directory, existing handoff and predecessor providers are unchanged.
