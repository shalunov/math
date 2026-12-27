# §8.11.1 — A fixed Zero-side announcement and its guarded quasitree

This is a local construction for the original model and arena. It supplies a fixed announcement, a reply interface and a single internal quasitree for that announcement. It makes no global strategy transformation, play lift, determinacy or lower-inequality claim.

## Endpoints

The namespace is IU8111DC.TreeGame.Challenge. The terminal file src/Z8111Result.lean has Git blob 5a94395f4a107acdd1be4654b805c3688424f373.

* Line 15, fixed_at_ask, reads the announcement and constructs the quasitree even when the legal original history ends at the ask depth.
* Line 26, fixed_announcement, fixes the enlarged ask node z, original letter a, announced tree Q, enlarged successor w, projected stem f, bound B, recursion table F, attractor X, rank graph G, descending strategy t and quasitree W. Every path in W with an X-prefix at depth n at or beyond the reply has a prefix at some depth m at least n in the original missing set. The path is outside the original payoff.
* Line 39, relative_fixed_announcement, takes internal choice from the actual Packed.origin of the parameter.

## Reading the proof

Z8111Ask evaluates the actual Strategy on the shell inverse of the ask prefix. Z8111Match proves equality of the readback for agreeing histories. Matching the next original letter is equivalent to equality of the original reply prefix and the projected stem. Z8111Reply proves the original, preannouncement and announced successor tests agree at that stem, and provides a legal answer for every such reply. Answer certificates may differ.

Z8111Guard defines Seen from the reply depth onward and Active as having seen X without yet seeing an original missing cylinder. W is obtained by Separation on the retained residual, testing every internal earlier position. Z8111Step proves the one-step equivalence, the stem law and pruning. Z8111Control uses residual_open_reachability for the table and Stable.strategy for a single selector on the entire residual. The first local mover is global False. Both parity translations hold for every model index.

Z8111Descent propagates entry along a finite admitted history by internal induction and proves a rank decrease on each admitted active edge. Z8111Freedom retains every legal move before entry or after a hit and every legal opponent move throughout. On an active False turn the selected option is legal and is the only permitted move. Z8111Hit applies the existing Replacement and Foundation argument Reach.no_descent on the sequence shifted to an arbitrary actual entry. It uses only the relevant individual edges. No whole-path adherence condition is required. Z8111Quasi identifies the residual node set with Q and collects the original-tree properties. Z8111Reuse fixes the same witnesses for every agreeing history and gives the matched-stem application.

## Exact dependencies

The 308 public project dependencies are in inputs/imports.tsv and source-order.tsv with the shalunov/math commit, repository path, Git blob, imports, source SHA-256 and checked object metadata for each. All 13 new rows, including the audit, have revision new. The only direct frozen import is R8111Result at ace0967eb40fc17549949ab4bdf759750dd46a0f, Git blob a0864d84fae0ba38e282c376b36548a362a8ab0d. Its ten production sources matched the public commit. R8111Select is 218feb201357da3eeec7153b37e9a7791861353e. H8111Shell is 4e41797d606488c2bc25a5721ddab34ca8916bce at 544d14c6a82150b206be185db783e27610920b81. The prior reachability manifests are preserved in inputs/setreach-source-order.tsv and inputs/setreach-receipts.tsv. inputs/match.log records the frozen checks. The prior modules were used unchanged without rebuilding or replaying them.

The printed context is InvariantChoice.tex at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. The two external specifications at sven-manthe/A-formalization-of-Borel-determinacy-in-Lean 42bc874b2357ca7e7573b31854a0d09761e11e41 are BorelDet/Proof/Zero/pre_lift.lean (c10444e6cadb909b8f385287c1ef5688ef99b828) and BorelDet/Proof/win_asap.lean (1316b2f10bd47eb77baa1c8984cf7598080d2ecf). Neither contributes an import.

## Verification

The stock tool information and original manifests are in inputs/. Lean is 4.35.0 with project Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679. order.txt lists the new modules. For each name in order the original strict Lean run used check with --trust=0, warningAsError, autoImplicit=false and relaxedAutoImplicit=false. The separate verify command used leanchecker --verbose on that name. The original logs are logs/<module>.log and logs/<module>.kernel.log. A successful production strict log is empty. The scripts refer to the original workspace layout in env.

receipts.tsv line 13 and source-order.tsv line 321 identify Z8111Result. The receipts include both exit codes, hashes of the original raw outputs, source and object checksums. logs/Z8111Audit.log lines 952–954 report the three terminal axiom results. declarations.tsv and axioms.tsv index 121 named declarations and structure fields including 59 theorems. The only axioms reported are propext, Classical.choice and Quot.sound.

SHA256SUMS lists every payload except itself.
