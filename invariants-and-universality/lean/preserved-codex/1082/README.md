# Reading the reals of the source model, §10.8.2

[Printed theorem and proof](https://github.com/shalunov/math/blob/3f2d0b875bfab4a08ce83d132bb51837d86d2012/invariants-and-universality/Source/iu-viii-main-random.tex#L76-L111) (source blob `407a7c8caa40765519f93417a85f9d04fcb486b2`).
The whole endpoint is [`IU1082.Conventional.new_rand_reals`](src/IUFixed1082.lean#L135-L160). It concerns given countable transitive set models of one sufficiently large finite fragment of ZFC, not their existence.

* Every supplied weak Borel reduction is used unchanged: on one fair-conull set of source randoms, all source-model reals belong to the actual target random extension at the original output.
* One source real omitted by all target random extensions rules out any weak reduction.
* When a weak reduction exists, the first uncountable ordinals internal to both models exist and the source ordinal is at most the target one.

The fixed fragment is specified by [81 closed membership sentences](receipts/sentences.tsv), including one ordinary Collection instance in the Collection presentation of ZFC. [`ModelsFixed` and `ctm_of_modelsFixed`](src/IUFixed1082.lean#L63-L133) derive the previously supplied CTM fields from external countability, transitivity, and truth of those sentences in each model. In particular the kernel-checked construction provides the canonical random carrier, interpretation and extension requirements; it does not assume an additional analytic-absoluteness or generic-extension premise. The exact [endpoint audit](audit/Endpoint.lean) checks the expanded statement, using the [earlier public client](../1082-scoped/src/IU1082Client.lean) unchanged.

## Original verification and exact source selection

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; [environment pins](receipts/environment.tsv). [Exact project order](receipts/modules.tsv) identifies the 75 reachable, unchanged public providers and the 37 exact new sources by path, Git blob, SHA-256 and direct imports. Paths beginning `src/` in that order belong to this directory. The earlier 1082-scoped public selector included three audit-only modules, which are not used here.

The [prerequisite exit records](receipts/prereq.log) and [strict compile records](receipts/strict-public.log) report trust-zero builds, with all 37 new modules warning-as-error and exit zero. All 37 [named kernel replays](receipts/named.log) passed. The six terminal roots and their transitive dependencies were accepted by the default kernel [from an empty environment](receipts/fresh-public.log). The [original audit output](receipts/endpoint.log) and [export inventory](receipts/export.log) report only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The only changes to the two published log excerpts are normalization of build/export paths and omission of the local search path. Raw strict log SHA-256 `9eb6f7634638822ac731b171c78c8bead3e6821669db4b3d820823c521686ffd`; raw fresh log SHA-256 `0cb014579d941ba6be3cd19005adfd6973bb076d99cc90670657a9c0bf1c0802`. The original source archive SHA-256 was `65979f5e411a48725b3c431f99bfa1ccf7fc07b8b2940be84841969086da041f`; normal sources and receipt text are published, not the archive or the binary export. No publication-time replay was performed.
