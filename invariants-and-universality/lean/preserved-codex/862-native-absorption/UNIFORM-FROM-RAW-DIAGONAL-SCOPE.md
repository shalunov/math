# Native uniform sections from the raw diagonal

The exact [native adapter](src/IU862NativeUniformFromRawDiagonal.lean) pulls the degree-pair test back to the original raw relation. From a literal same-model arbitrary-law diagonal for that relation and a genuine degree-representing row probability, it gives uniform sections at every representative of each good degree. The binary absorption equivalence then follows on the original carrier under the stated inputs.

This does not construct the raw diagonal or representing row law, identify the separate §8.2.2 supplied model with this one, or prove the countable absorption conclusion. It adds no complete numbered result.

[Exact sources and receipt hashes](receipts/uniform-from-raw-diagonal-source-order.tsv) · [Public providers](receipts/uniform-from-raw-diagonal-public.tsv) · [Original strict and named stdout](receipts/uniform-from-raw-diagonal-strict-and-named.log). Stock Lean 4.35.0 trust-zero, strict exit 0, seven fresh direct named kernel proof-term checks and only standard axioms; no separate `leanchecker` or reusable binary output. Original combined input SHA-256 `4c073f68570c4bb56a28272eaadd9e68ed0f8e55f312566f6b4e0b0106d225b9`.
