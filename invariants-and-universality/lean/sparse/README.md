# Chapter 17

These declarations correspond to the [checked 422-page snapshot](https://github.com/shalunov/math/blob/a6627a05095029124778a2cc4c558f0a2bdf80bb/invariants-and-universality/Invariants-and-Universality.pdf), Git blob `13720b5287ce36e372ebfbc9db04b0a879b492e5`.

| Book result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 17.4.6, physical pp. 376–377 (`uni:val:sparse`) | [`IU.Root.BlockIncidence.InternalSparse.PairedAligned.uni_val_sparse_full`](SparseAligned.lean) | At ℵω and every fixed uniform length L≥2: distinct exact induced and isometric budgets, including both internal same-class bounds. The induced budget is the real-subset cover Eλ; the isometric budget is ordinary capped exact-valency universality v(λ)=max(Eλ,Cλ). The lower bounds permit arbitrary hosts of size at most λ. The internal class has infinite minimum degree within every nonbridge base block before subdivision. Both isometric upper bounds at the actual v(λ) also hold at arbitrary singular λ. |
| Lemma 17.5.1, physical p. 377 (`uni:val:strongreflection`) | [`IU.Root.StrongReflection.uni_val_strongreflection`](StrongReflection.lean) | For every singular λ, v(λ)=1 implies that s(t)=1 for every sufficiently large t<λ. The local count concerns valency-preserving induced embeddings and permits guest degrees equal to t. |
| Theorem 17.5.2, physical pp. 378–381 (`uni:val:D`, including `uni:val:sorted`) | [`IU.Root.TwoPosition.uni_val_D`](TwoPositionExactTheorem.lean) | Countable-cofinality equivalence, the uncountable-cofinality case under the printed accumulation condition, and both directions of the exact consecutive-layer reduction. The countable scales are constructed; the uncountable branch uses the literal condition at nonzero limit indices. |
| Lemma 17.5.3, physical p. 379 (`uni:val:caps`) | [`IU.Root.TwoPosition.ColorAmalgamation.uni_val_caps`](TwoPositionColorAmalgamationJoin.lean) | One colored, labeled host with the actual per-color caps min(t,cγ), from eventual s(t)=1 above a>2^χ as printed. Labels bound actual degrees and remain below λ. |

## Bounded blocks and whole neighborhoods

| Book result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 17.4.2 (`uni:val:menus`) | [Branch-menu theorem](Ch17ExactMenuTheorem.lean) | Exact joint numbers for graphs and forests, with the arbitrary-host graph comparison and eventual one-host criteria. |
| Corollary 17.4.3 (`uni:val:block`) | [`IU.Root.BlockIncidence.WholeStar.uni_val_block`](Ch17BoundedComponentsExact.lean) | The forest joint number at ℵω and one capped valency-preserving isometric host for graphs whose blocks are bounded below λ separately in each connected component, at every non-fixed-point singular strong limit λ. |
| Theorem 17.4.4 (`uni:val:whole-stars`) | [`IU.Root.BlockIncidence.WholeStar.uni_val_whole_stars`](Ch17WholeStarsExact.lean) | For every infinite μ, at λ=μ⁺ω, the exact graph and forest covering budgets with isometry, exact valencies, blocks onto blocks, and entire ambient stars at guest degrees ≤μ. Arbitrary graph hosts give the same graph budget; one host suffices iff 2^μ<λ. |

The two endpoint source files report their axiom dependencies. Both were separately checked with stock Lean and independently reimported; this is not a hosted verification or a claim of complete Chapter 17 coverage.

No forcing theorem or general cardinal-arithmetic independence claim is formalized in this lane. For the other numbered results, see the [complete proof index](../Recent-coverage.md).

## Source replay

Run `bash replay.sh sparse` from the parent Lean directory using its committed Lean 4.35.0 and Mathlib lock. Allow at least 128 MiB for the temporary project objects, separate from the stock libraries and cache. To reuse a prebuilt pinned cache, set `IU_MATHLIB_LEAN_PATH` as in the [parent README](../README.md). No previous project .olean inputs, import-only compatibility shims, or generated build products are required. `CheckChapter17.lean` reports the earlier three results; `TwoPositionExactTheorem.lean` reports the axioms of 17.5.2. Its eight added source modules passed a targeted stock Lean 4.35.0 module check with pinned dependencies. An independent replay checked all 1,430 project declarations reachable from the final theorem against a stock-only kernel. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. A clean rebuild of the full 112-module lane was not run.

Attribution: Apache-2.0, as in the repository root. The Mathlib adaptation in `BlockIncidenceMetric.lean` retains Kyle Miller’s attribution.
