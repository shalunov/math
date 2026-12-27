# §17.9.5 · Normalizing the host roster

This is the host construction for lines 5721–5751 of Boundary-of-Universality.tex at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. All declarations in the new proof files are in IU1795.Ordinary.Normalize. The terminal theorem is ordinary_host_normalization_17_9_5 in src/OrdinaryHosts1795.lean, line 51. The reusable construction is normalizeHosts in src/NormalizedHosts1795.lean, line 50.

## Scope and inputs

Presentations takes an internal functional graph L on the list ordinal J and an internal set Y bounding all row carriers. Each graph value is a nested ordered tuple of carrier, unit, multiplication graph, inverse graph, topology, initial segment of K and global base graph. Row.Laws uses genuine set functions for multiplication, inverse and the indexed open sets. It includes the group equations, topology with unions over internal families, Hausdorff separation, continuity and refinement at every point. The index set is a downward closed subset of the presented ordinal K. The base need not be injectively enumerated. There is no bound on the set of all translates.

The alternative at each row is either an internal compatible distance or a conjugation-invariant neighborhood base. The distance graph has nonnegative real values coded by inhabited rounded upper cuts of positive dyadics. Compatibility means the balls are open and refine open neighborhoods. No joint choice of metric or SIN witnesses is needed. A Clock enumerates the actual omega segment. The theorem supplies existence of a clock and works for every such enumeration.

A common carrier bound Y is input. The construction derives an internal bound for the tuple codes from Y and K and separates their exact range. It forms the exact union of the row carriers by separation on Y. No unbounded union or collection principle for arbitrary carriers is invoked. Producing a bounded internal roster with its global base graphs from raw weight bounds alone remains a separate collection and choice problem. Identity neighborhood lists alone do not provide the input global bases.

## Results

* ExactDiagram and Reads identify the five internal Hosts sets, with the original host and base indices. Normalized.identities is a single internal graph selecting the identity subfamilies. The literal Hosts.Basis and Hosts.Operations follow for all presented rows.
* The SIN proof symmetrizes an invariant neighborhood by internal separation and inverse continuity. It chooses an original indexed open inside that neighborhood and proves both shrink implications and uniformMul.
* The metric proof builds the internal graph of the radii 1/2^k and applies the existing leastGraph to obtain a stream of original indices. MetricStream.cofinal and MetricStream.separates use that same stream.
* Normalized.cofinal and Normalized.obstruction apply the checked product obstruction. A single internal test graph refines every original open identity neighborhood in every row. The missed table per arity and ordering precedes the host, test and point data. Product disagreement still concerns the original suitable tests and pointData.
* HostsBySets retains the original Boolean and Cohen alternatives, the generic set g, U M P g, and the continuum and initiality clauses. HostResult keeps the previous ProductResult and uses its witnesses for the construction.

This work stops before the omitted guest constructions. It does not establish the whole printed theorem.

## Evidence

The 27 original modules are byte-identical to commit 4a5d9b0a825cd36d8dd1ce72f64f31d5d104c701. The entry module OrdinaryProduct1795 has Git blob 9529bea983c2eeb9d0a6c30567e9da9e620bce96. The new compilation used the previously checked imports as built. No donor was rebuilt or kernel-replayed.

The file order lists the new proof modules in dependency order. manifests/ordered.tsv records the canonical project order, immutable public pins, source hashes and direct imports. The final row is the audit. manifests/closure.tsv covers all reachable compiled modules. manifests/spine.tsv records the 27 public blobs in their original order. manifests/delta.tsv lists declarations by source and line. manifests/sources.tsv gives byte counts and SHA-256 of concatenation in source order.

The compiler flags were -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false. Each new module has a strict log and its own leanchecker --verbose log. receipts/compiled.tsv indexes hashes and exit codes. checks/HostAudit1795.lean prints the input and output definitions, checks theorem signatures and requests axiom reports for all new declarations. receipts/HostAudit1795.strict.log is the raw report. receipts/axioms.tsv is its normalized list. receipts/versions.log identifies Lean, Mathlib and the remaining packages. SHA256SUMS covers the normal sources, evidence, scope and local checking scripts. The build directory is local compiler output.
