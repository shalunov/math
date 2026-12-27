# §8.11.1 — Zero's finite positive lift

The terminal source is `src/P8111Result.lean`, Git blob `279e5fc4e1cff81571d9bf7b7b4de14f89c76971`. Both endpoints belong to `IU8111DC.TreeGame.Challenge`.

* Line 16, `positive_finite_lift`, starts with the original fixed offer, the matching letter, a history h in the announced Q and length at least finish. It produces an absolute True attractor on Q. A clear finish stem gives a successful reply. If h stays clear, the result includes its finite enlarged lift, projection, length and positive mark.
* Line 36, `fixed_positive_client`, applies the original `fixed_announcement` to a coded strategy and fixes one True table before quantifying over agreeing histories. Different legal replies can use the same table. The input choice is the original internal choice used to obtain the fixed offer.

All indices, graphs and sets are internal to the arbitrary IU823FO.Model. Only the actual announcement must agree with the given strategy. There is no assertion about following it at later turns. The construction stops on leaving the safe domain. It gives no phase switch, infinite lift, global strategy map, general cover, determinacy, lower inequality or numbered theorem.

## Construction and selectors

* P8111Region uses `Reachability.attractor` on the announced pruned tree itself with the original missing-cylinder goal intersected with Q and absolute reacher True. Its table is independent of the previous False guard. Clear checks every cut from reply through the current internal length, inclusive. Separation constructs defense R from the residual of Q at b, the finish prefix.
* P8111Pruning retains exactly the stem prefixes through b. Its forced child rule handles the shorter histories. From b onward the allowed moves are precisely the Q moves staying outside X. Stable.some_out proves pruning. P8111Success translates both parities using finish = ev (S k) and applies Stable.all_out to every True move. This yields Second at b. A bad Body path would give an actual missing prefix at or above reply by long_miss, hence a stage-zero hit by Stable.hit. Ready.success proves Success for R.
* P8111Origin and P8111Medium recover the strategy-selected short history and the original reply letter x. Origin.answered uses Fixed.Announcement.reply_iff with this specific positive certificate. It proves the legality, projection, carried set and positive mark of the enlarged finish node.
* P8111Word and P8111Run construct the enlarged graph on the original model length. Its initial segment is that exact finish node. Each later letter pairs the original move with the residual of R at the next raw cut. Origin.tail_rule gives both directions of the legal label equation. P8111Lift records all finite readbacks. Conditional uniqueness uses the existing Negative.fixed_unique with the same projection, short history and answer. It implies truncation.
* P8111Domain proves exact domain membership by safe_iff and excludes every extension of an unsafe prefix by unsafe_excluded. P8111Family supplies one internal lift graph on the safe extensions of b. Its starts, coherent, prefixes and ordered fields establish lookup at b and restriction under all ordered cuts from finish onwards. Family.shared_reply checks agreement of the finish cut for the same original stem and reply letter. P8111Branch separates the safety condition for the answer from that for lifting the input. P8111Result packages the two public heads.

## Frozen sources

The 333 dependencies in `inputs/imports.tsv` are pinned to shalunov/math, with commit, path, Git blob, direct imports, source SHA-256 and original checked object metadata. The only direct frozen import is N8111Result at b2f10801e8501e10b3ceee9792b30002679d6f7e, blob e368fb4c73f3ee5566cfeb76fd8e76c6d152be58. The original manifests are inputs/neg-source-order.tsv and inputs/neg-receipts.tsv. The prior audit is excluded from the import graph. inputs/match.log records the local hash checks. All earlier proofs and receipts were preserved without replay.

Z8111Result and Z8111Reply at 11cd87e904fa6bb0fc6bb03a235f9206fd6d0648 have blobs 5a94395f4a107acdd1be4654b805c3688424f373 and 1ca43fc4499950d8d27f03a2578fb8e4142e38d7. H8111Shell and H8111Rules at 544d14c6a82150b206be185db783e27610920b81 have blobs 4e41797d606488c2bc25a5721ddab34ca8916bce and 7dc9ad89d2841b9c5e7db54cfb7c963d696d6416. R8111Result at ace0967eb40fc17549949ab4bdf759750dd46a0f has blob a0864d84fae0ba38e282c376b36548a362a8ab0d.

The mathematical context is InvariantChoice.tex at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. The external reference BorelDet/Proof/Zero/lift.lean at sven-manthe/A-formalization-of-Borel-determinacy-in-Lean 42bc874b2357ca7e7573b31854a0d09761e11e41, blob fda22e505b0a764d049a41ea7c3aeb4a0a463250, supplies no Lean import.

## Original verification

The archive includes the new sources, objects and raw logs. inputs/821-toolchain.txt records the stock Lean 4.35.0 and leanchecker hashes. The original manifests pin Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679. The scripts refer to the original local layout in env. order.txt lists the 12 production modules followed by P8111Audit. source-order.tsv appends these to the frozen import map. Each strict check used --trust=0, warningAsError=true, autoImplicit=false and relaxedAutoImplicit=false. Separate kernel checks used leanchecker --verbose with the explicit module name. Production logs are empty on success.

The top module is at receipts.tsv line 13 and source-order.tsv line 346. Its raw outputs are logs/P8111Result.log and logs/P8111Result.kernel.log. The checked audit includes all 150 explicit declarations and fields, including 62 theorems. logs/P8111Audit.log lines 400–444 contain the two types. Lines 1198–1199 show only propext, Classical.choice and Quot.sound for both endpoints. axioms.tsv maps the audit results to exact raw lines. SHA256SUMS covers every payload except itself.
