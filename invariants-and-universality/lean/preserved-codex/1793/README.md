# §17.9.3: An additional range of host cardinals

[`IU.More.uni_more`](../../group/AdditionalHosts.lean#L724) proves [the original printed result](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5671-L5681), label `uni:more`, from the actual universal-model construction. For `ℵ₀ ≤ λ ≤ κ` and `2^<κ = κ > ℵ₀`, each specified tensor class and group class has one host. The proof also calculates the weak-array number using actual free inputs. It does not assume `κ^ℵ₀ = κ`.

The host conditions use actual abelian groups and commuting multilinear maps, with the printed separation and bounded-arity conventions for families, and actual group embeddings for all three group laws. Group hosts are covered both internally and in the unrestricted ambient group class. See [the singular specialization](../../group/AdditionalHosts.lean#L735) and [the beth-omega example](../../group/AdditionalHosts.lean#L742).

The source takes the genuine pinned [`GroupUniversality`](../../group/GroupUniversality.lean) as its only project import. Use the [exact source order](source-order.tsv) with the book's stock dependencies. The result is stated on the concrete hosts; a separate translation into the older named `JointGroups` coded-cover constants is not checked here or claimed.

[Original displayed verification](receipts/producer.txt) · [Checks and provenance](verification.md) · [Hashes](SHA256SUMS)
