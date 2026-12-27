# §8.11.1 — Finite negative lift for the Zero-side announcement

The terminal source is src/N8111Result.lean, Git blob e368fb4c73f3ee5566cfeb76fd8e76c6d152be58. Both endpoints are in IU8111DC.TreeGame.Challenge.

* Line 14, negative_finite_lift, takes the original FixedOffer, the exact matching next letter, membership of the input history in W and an actual missing prefix between finish and the input length, inclusive. It returns the least index m, witness b, an index graph I, a lift graph J, the Failure certificate, all finite readbacks and compatibility with every original legal extension.
* Line 38, fixed_negative_client, takes the original strategy and uses the published fixed_announcement. It first fixes the offer and then applies the finite result conditionally on those same three inputs.

All lengths and cuts are internal to IU823FO.Model. The proof does not infer a missing prefix from attractor entry on a finite history. It makes no assertion of adherence to the input strategy beyond its actual selected announcement. Infinite lifts, the other branch, global strategy maps, determinacy and the numbered theorem are outside this result.

## Construction

N8111First and N8111Witness use the definable candidate predicate and IU823FO.Machine.least, which uses Separation and Foundation on model omega. first_iff, Located.smallest and Located.stable give exact least-index readback on every original history extending b. N8111Origin obtains b in W and Q by actual prefix closure, and identifies the strategy-selected announcement at the same ask prefix.

N8111Medium constructs the answer by appending the raw reply paired with residual T T.nodes b to the actual enlarged short history w. The proof uses Fixed.Announcement.reply_iff, proves the failure condition in Q and checks membership in the arena's negative set at finish. The negative set is defined at that exact length.

N8111Graph uses Replacement to draw one internal word of the original length. It keeps the entire enlarged history through finish and labels each later letter with the residual of the answer tree at the next original prefix. N8111Raw and N8111Run verify the projection and carried labels for all model indices and the equivalence with the only permitted ordinary rule. N8111Unique proves uniqueness given the projection, the fixed short history and the carried answer. It then proves truncation by this conditional uniqueness.

N8111Lift records raw and enlarged node, letter and projection equations. N8111Cone and N8111Extension construct the graphs on exactly the cone of legal original extensions of b. The witness b itself is included. Earlier histories are outside the graph domain. Later extensions may leave W and Q. N8111Family includes coherence at every pair of ordered cuts from m onward and projection for each legal one-move extension. The two graphs have actual model-set domains and values.

## Immutable inputs

All 320 frozen dependencies are public in shalunov/math. inputs/imports.tsv gives commit, path, Git blob, direct imports, source SHA-256 and original checked object metadata in dependency order. source-order.tsv appends 13 production modules and one audit at revision new. The only direct frozen import is Z8111Result at 11cd87e904fa6bb0fc6bb03a235f9206fd6d0648, blob 5a94395f4a107acdd1be4654b805c3688424f373. All twelve frozen Zero source blobs matched the public revision.

Z8111Reuse is 11b047b22b823b54377551cf8649c78cc648d159 and Z8111Reply is 1ca43fc4499950d8d27f03a2578fb8e4142e38d7. H8111Rules and H8111Arena at 544d14c6a82150b206be185db783e27610920b81 have blobs 7dc9ad89d2841b9c5e7db54cfb7c963d696d6416 and 217d04265c6f3b207b3f1a20329ec6c33832c847. inputs/zero-source-order.tsv and inputs/zero-receipts.tsv are the original prior manifests. inputs/match.log records the frozen source, object and receipt checks. No frozen proofs were rebuilt or replayed.

The mathematical context is InvariantChoice.tex at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. The external mathematical template was BorelDet/Proof/Zero/lift.lean from sven-manthe/A-formalization-of-Borel-determinacy-in-Lean at 42bc874b2357ca7e7573b31854a0d09761e11e41, blob fda22e505b0a764d049a41ea7c3aeb4a0a463250, especially LLift.takeMin, liftMedium_mem and lift_mem. It supplies no proof import.

## Verification

The stock Lean 4.35.0 and leanchecker hashes are in inputs/821-toolchain.txt. The original project manifests use Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The scripts use the original local directory layout in env. order.txt names the new modules in order. Each strict check used --trust=0, warningAsError=true, autoImplicit=false and relaxedAutoImplicit=false. Each separate named check used leanchecker --verbose. The original outputs are logs/<module>.log and logs/<module>.kernel.log. A successful strict production log is empty.

receipts.tsv line 14 and source-order.tsv line 334 identify N8111Result. The raw strict and kernel exit and checksum records bind each source, checked object and log. declarations.tsv and axioms.tsv cover all 146 explicit named declarations and structure fields, including 58 theorems. logs/N8111Audit.log lines 1116 and 1117 report the two endpoint axiom results. Only propext, Classical.choice and Quot.sound appear.

SHA256SUMS covers all payloads except itself.
