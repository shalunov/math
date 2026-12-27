# §8.6.3, second assertion only — partial result

## Status

No proof of the whole corollary is claimed. The first assertion and all prior evidence remain as received. None of the 75 retained modules was rebuilt or replayed. The new 32-module chain starts at the exact IU863Borel and ends at IU863Excess. All 32 passed strict compilation and individual named stock kernel checks. The ownership and axiom audit covered 418 explicitly named declarations. The only axioms found were propext, Classical.choice and Quot.sound.

The source of the printed statement is shalunov/math, 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, invariants-and-universality/Source/InvariantChoice.tex lines 879–902, blob 2cc034353cd9a50c6549fd7924becdadce71f143. The new argument uses the countable-fiber readout idea of Source/iu-viii-main-decoder.tex at that revision. The action used here has involutions of a forest of columns in place of the manuscript's free group presentation. Its expansion estimate is outstanding.

Every new proof works on the existing IU823FO.Model, with its own membership, internal omega, graphs, reals, programs, degrees, internal AD and dyadic exceptional covers. The lengths in all statements can be nonstandard. The original definitions and types of Undecoded, cofinal_of_counterexample, localize, Success, selector_excludes_core, Match, CountableFibers, Tagged, Borel and AE are printed in logs/telescopes.log. The retained IU863Reduction has Git blob dc449cb4e90c0d627010f7d0bdeb364309327c4c. No presupposed finite-slice theorem, lift, regularity premise or computation oracle was added.

## Checked statements

Names below are relative to IU863.Labels. See logs/audit.log for the exact type and ownership of the endpoints.

* IU863Numbering.lean line 141 proves numbered_inverse. For every tagged entry of the original graph, a model-natural tag carries the first bit and column number. The tagged record has a unique definable inverse. The proof refines the cylinder information by least witnesses for the original Borel code. It constructs an internal chain of derivatives and intersections. An unisolated residue would produce a limit in the fiber escaping its entire internal roster.
* IU863Transitions.lean line 128 proves Prefix.common_table. For the actual matched list, every requested accuracy and internally finite family of shifts admit one prefix table. It returns a child tag and an actual finite oracle program on every applicable transition. This uses the retained local approximation results on the same model.
* IU863Omission.lean proves Masking.both_halves and Masking.omissions_large. The proof matches the same output degree after masking and after exchange of halves. It never infers that one entry computes a real from a join of different entries. Failure of the half computation cannot be covered at cost 1/8, independently of how small the table's exception becomes.
* IU863Run.lean proves tables_of_selector at the given b and c using localize and the retained trim operation. The cofinal_tables proof uses the literal cofinal_of_counterexample. Masking.Constrained requires every retained node to be in the original fiber with this same b and c.
* IU863Decoder.lean line 63 proves Search.payload_computes. If a strict-majority descent certificate exists, the tagged pair computes the certified payload. Positive rules add numerical facts to an internal agenda. The search checks all eleven register instructions and evaluates valid subprograms with recursively queried parent oracles. A ballot only needs a strict majority of justified children. Soundness at every internal depth follows by intersection of two majorities. No halting test on missing branches and no certificate oracle are used.
* IU863Survival.lean proves Vote.dies_iff. Failure of a live relation is equivalent to failure at some internal finite depth. The proof obtains a single cutoff for the internally finite collection of children. IU863LevelError proves that failure of the 1/8 cover bound is already witnessed at a finite level. IU863FiniteBoard turns the input exception and all depth tests into two numerical tables at a common even width.
* IU863Excess.lean lines 63, 68 and 77 prove finite_excess_of_undecoded, finite_excess_of_selector and finite_excess_of_counterexample. The first maps the literal Undecoded under internal AD to Vote.Excess M h k for every model-natural h and k. The second starts with the alleged selector at arbitrary fixed c and b above the existing failure threshold. The third preserves the original map, pushforward and cofinal constrained fibers. The whole endpoint IU863.printed_inverse_fibers_8_6_3 is absent.

## First unproved obligation

A sufficient new head is the following proposition, which has no determinacy or selector premise.

    ∀ M : IU823FO.Model.{u}, ∃ h k : IU823FO.N M, ¬ IU863.Labels.Vote.Excess M h k

This is a finite counting problem for this particular action. Vote.Excess is defined in IU863FiniteBoard.lean. At width t = 2m the excluded words have fraction at most 2^(-(k+4)). At depth zero all pairs are accepted. Outside the two parent exceptions, more than h successful children among 2h imply acceptance at the next depth. Rule.apply transports the finite word test to arbitrary extensions. Excess requires the failure fraction on (a, mask a) to be strictly larger than 1/8 at some internal depth. Proving the displayed negation would contradict finite_excess_of_undecoded and finite_excess_of_selector directly. No such negation is imported, assumed or proved in this delta.

### Mathematical route still to be formalized

The following calculation gives a proposed choice h = 32 and k = 6. It is guidance for the remaining proof and carries no Lean receipt.

1. Split the word into its left tape w and right tape u. At k = 6 the global exclusion fraction is at most 1/1024. The right prefixes with conditional exclusion fraction greater than 1/64 occupy at most 1/16. On every other section fix u. A mask translates the left tape by one bit per row. Treat all such row masks at once. A child advances the row mask by inc and retains u.
2. On the left tape the required estimate is that if a clopen set B has fraction q ≤ 1/8, then the set H with at least 32 of the 64 rolls in B has fraction p ≤ q/2. One approach uses finite Walsh characters on a common refinement including the shifted supports. The pullback of a character with nonempty support S has support up(j,S). Orient these incidences by the maximum column. Every S has at most one non-increasing image by Masking.expands_except. Every target has at most one incoming strictly increasing edge, using the inverse row shift and flip_twice. This argument does not require the action to be free on malformed column words.
3. Split the nonconstant Fourier pairing at those two edge classes. In each class one side has multiplicity at most one and the other at most 64. Two applications of Cauchy–Schwarz and Parseval give 32p ≤ 64pq + 16√(pq). Hence 24p ≤ 16√(pq), so p ≤ 4q/9 ≤ q/2. A proof inside the model must establish the finite sums, orthogonality and estimates at internal lengths. External standard-length counting cannot supply them.
4. For each good section, induction on depth would then give a uniform failure fraction at most 1/16 over row masks. The two parent errors cost at most 2/64, and the children cost at most (1/16)/2. Recombining the sections gives at most 1/16 + 1/16 = 1/8. This would exclude the finite table violation.

## Manifest and checks

Apply the second/ directory alongside the unchanged src/, obj/, deps/ and extension/ of the original retained environment from turn 01a2b494-a26e-72a2-ab37-6a9d36243fa0. This is a source delta. It contains neither the old archive nor object files. The retained source package IU863-internal-diagonal-and-lift.zip had SHA-256 041836c063d9f96859cc6778821004dfbdfa340e3dae4b90058f4ec9dc53bf97. The original extension/order.tsv is bound by SHA-256 d630b3713459677aed56f033bd758d1e146d5ef3638b82b19b34f2f21d0b92cf. This manifest fixes the 58 public dependencies, 10 retained 863-internal modules and seven previous extension modules. Each row includes the source and object identities, source path, imports and Git blob. The retained public snapshot for that manifest was 1c0e64a049f92c85189bf3eb685820ef40514e41. IU823Sem is blob cbe1f725be043e444e5f16257b3625948aee1e46, and CohenModel is cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9. The new order.tsv appends the 32 modules in check order, with the same source and object identifiers. All new sources are present here. No new nonpublic provider is required beyond the retained input.

The checker was stock Lean 4.35.0, revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The project Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. The imported closure needs only stock Lean outside the listed modules.

* From second/ the command sha256sum -c SHA256SUMS checks all supplied files.
* inputs.py verifies every retained source and object and the original dependency order. logs/inputs.log records the exact compiler binary hashes, script checksums, telescope print and input comparison.
* check.sh only operates against the compatible old cache. Its original run produced logs/strict.log with -t0, both automatic implicit settings disabled and warnings as errors. logs/kernel.log records a separate named leanchecker invocation per new module. logs/audit.log contains the fresh type, ownership and axiom audit. Each stage binds the preceding receipt. Rechecking would replace these logs and requires the retained objects.
* receipts.py verifies each recorded command, exit, module identity, source and object digest, ownership and axiom name against the local build. logs/receipts.log records that check. The scripts do not build the retained imports.

