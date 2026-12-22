# Chapter 17

These three declarations correspond to the [422-page Edition VIII PDF](../../Invariants-and-Universality.pdf), whose version at the parent commit has Git blob `13720b5287ce36e372ebfbc9db04b0a879b492e5`.

| Book result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 17.4.6, physical pp. 376–377 (`uni:val:sparse`) | [`IU.Root.BlockIncidence.InternalSparse.PairedAligned.uni_val_sparse_full`](SparseAligned.lean) | At ℵω and every fixed uniform length L≥2: distinct exact induced and isometric budgets, including both internal same-class bounds. The induced budget is the real-subset cover Eλ; the isometric budget is ordinary capped exact-valency universality v(λ)=max(Eλ,Cλ). The lower bounds permit arbitrary hosts of size at most λ. The internal class has infinite minimum degree within every nonbridge base block before subdivision. Both isometric upper bounds at the actual v(λ) also hold at arbitrary singular λ. |
| Lemma 17.5.1, physical p. 377 (`uni:val:strongreflection`) | [`IU.Root.StrongReflection.uni_val_strongreflection`](StrongReflection.lean) | For every singular λ, v(λ)=1 implies that s(t)=1 for every sufficiently large t<λ. The local count concerns valency-preserving induced embeddings and permits guest degrees equal to t. |
| Lemma 17.5.3, physical p. 379 (`uni:val:caps`) | [`IU.Root.TwoPosition.ColorAmalgamation.uni_val_caps`](TwoPositionColorAmalgamationJoin.lean) | One colored, labeled host with the actual per-color caps min(t,cγ), from eventual s(t)=1 above a>2^χ as printed. Labels bound actual degrees and remain below λ. |

Theorem 17.5.2, the global two-position theorem, is not claimed. No forcing theorem or general cardinal-arithmetic independence claim is formalized in this lane.

## Source replay

Run `bash replay.sh sparse` from the parent Lean directory using its committed Lean 4.35.0 and Mathlib lock. Allocate at least 64 MiB for the temporary project objects, separate from the stock libraries and cache. To reuse a prebuilt pinned cache, set `IU_MATHLIB_LEAN_PATH` as in the [parent README](../README.md). No previous project .olean inputs, import-only compatibility shims, or generated build products are required. `CheckChapter17.lean` reports the three exact theorem dependencies. The local checks use only `propext`, `Classical.choice`, and `Quot.sound`. The named source boundaries and selected kernel closures were independently checked; a clean rebuild of the full 104-module lane was not run.

Attribution: Apache-2.0, as in the repository root. The Mathlib adaptation in `BlockIncidenceMetric.lean` retains Kyle Miller’s attribution.
