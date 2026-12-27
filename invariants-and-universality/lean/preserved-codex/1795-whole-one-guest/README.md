# §17.9.5: One guest omitted by the whole list

[`IU1795.Forcing.forced_one_guest_abelian_17_9_5`](IU1795abelian/src/ForcedAbelianGuest1795.lean#L54) proves the [printed theorem](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5721-L5736) in full Boolean forcing semantics. It covers both Cohen specializations and the general partition-count extension with its actual continuum guard. A single guest for each of the printed alternatives is excluded from the entire short list, with the topological embedding tested in both directions:

* a complete metrizable Boolean group;
* a complete metrizable elementary abelian group at each fixed prime, with commutativity checked on the same omitted operation;
* a real Banach additive group for each real exponent (p>2), with the stated density bound and Clarkson inequality.

The ordinary-model construction in the first deposit, the full Boolean name theorem in the second, and the explicit abelian theorem in the third use the same checked source chain. The final theorem has no supplied countable hull, model bridge or selected generic as a premise. See the [final scope](IU1795abelian/SCOPE.md), [full forcing scope](IU1795truth/SCOPE.md), and [original named endpoint replay](IU1795abelian/receipts/ForcedAbelianGuest1795.kernel.log).

## Verification and original evidence

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The source, object digest, strict outcome and independent named replay are recorded in the [final checks](IU1795abelian/receipts/compiled.tsv). The [ordinary check chain](IU1795density/manifests/stages.tsv) and [full Boolean checks](IU1795truth/receipts/compiled.tsv) preserve the original outcomes. No new replay or hosted verdict is claimed by this delivery. No compiler objects are distributed.

Run `python3 verify-delivery.py` from this directory to reconstruct and check all 914 original normal members in memory. [Delivery maps](delivery/) give the original byte counts, SHA-256 and Git IDs. The original `.lean` files and small receipts are in their normal depot paths. Large receipts are split at line boundaries. Repeated cumulative ordered, observed and closure tables are represented by [plain-text shared lines](ledger-parts/) and per-table assembly maps; the published repository does not duplicate identical cumulative rows. The reversible work-root markers do not change any Lean source. The 230 already public project sources remain pinned by the original manifests and can also be found in [PUBLIC-SOURCE-PINS.tsv](PUBLIC-SOURCE-PINS.tsv).
