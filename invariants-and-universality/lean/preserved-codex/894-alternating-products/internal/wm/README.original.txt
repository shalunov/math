# Internal finite ordered experiments

The checked entry point is `import CohenInternal.Word`. All new names are in `CohenWords.Internal`. The results use an arbitrary `IU823FO.Model`, its own `N M` and `Real M`, and the book’s `AD M`. Word lengths, depth cutoffs, numbers of tickets, vectors of sample targets, and program codes all range over the model. The endpoint is checked up to the provider applications described below.

## Endpoints

* `theorem_3_1 ad den A W n` proves both conclusions for one full set of earlier tuples and one common category bank at each such tuple. `category_word` and `mixed_word` give the separate clauses.
* `lemma_3_3 ad den A W n` gives the same recovery at every final tape avoiding the indicated effective null Π₃ classes. The extra fixed-generic case is `generic_weak (LeastPred.Internal.recover ad A G g) r`.
* `corollary_3_2 ad den gen A` constructs one function in M on actual degrees. Its input is the final degree. It returns the length, positions of fair letters, and graph of the chronological prefix degrees. The word and length are quantified after the rule. `decode_word` specializes that result to a particular alternating word.

The source statements can be read in Word.lean, WeakWord.lean, Experiment.lean, Category.lean, Lottery.lean and Failure.lean. The internal degree rule is in Rule.lean. The degree trace and peeling argument are in Parse.lean and Decoder.lean.

## Exact external applications

`den` is `fun {_} d p => FirstJump.Internal.Shifted.dense_cylinder ad d p`. The type `Density M` expands the existing provider's Region, Positive and NearFull statements, including the same factor of 100. `gen` is `LeastPred.Internal.generic_residual`. Fixed-generic recovery uses `LeastPred.Internal.recover`. Interfaces.lean checks the argument expressions with the three literal expanded signatures as local variables. It declares no provider. Link.lean.in gives the four named invocations for a workspace with the provider objects. See evidence/Interfaces.txt and evidence/Link.txt.

The nominal link remains unchecked. Predecessor.ModelMeeting imports Predecessor.ModelPrograms, whose first import is FirstJump.Internal.Shifted.Density. The missing internal Density object and its immediate predecessor Adjoin have hashes in BridgePins.txt. The broader Predecessor.Model chain also mentions FirstJump.Minima.Internal.Null and FirstJump.Internal.Estimates.Content. Imported provider source and compiled packet hashes appear in ProviderSource.sha256, LeadImports.txt, LeadObjects.sha256 and Packets.txt.

The supplied ordinary FirstJump.Shifted.Density object was retrieved, verified and used in an isolated overlay. Its direct import stops at FirstJump.Shifted.Game. Bridge.sha256, BridgePins.txt and Bridgeprobe*.txt record the exact result. The ordinary and internal providers are distinct. No old dependency was rebuilt. The prior ordinary proof remains unchanged.

## Proof organization and changes of estimates

The effective search uses nested nonempty and strict half-mass projections. acceptedL_iff and first_table supply their semidecision and unique committed search. Selected.budget sums the charges over all model-coded cylinder tuples. cat_forward and mix_forward pull the tests back through the actual ordered joins. category_local and the density adapter localize a large failure event, and the resulting high rectangle intersects any accepted event.

ReverseTable.paid controls every deadline by the last cheap stage. First certificate per bit makes a partial reverse index coherent. atom_below obtains a genuine Turing computation from effective majority projection. prefix_decay and uniform_decay use bounded convergence in the model. common_price bounds the violating deadlines for the entire finite ticket set. This permits a clopen count at a common horizon without assuming the guards themselves are monotone.

average_later propagates error through the earlier coordinates in their original order. matrix_markov transposes two actual finite sums. common_depth bounds observations off two open exceptions. A fair step allows a factor eight in place of the manuscript's factor three. The initial target at depth n is consequently at most 2^-(3n+1). No common cutoff over all earlier tuples is assumed. gate_fair derives a cutoff away from a small set by eventual_all.

Both finite lotteries use the book’s Grid. Every grid cell is independently selected when its value is zero. The category lottery discards overweight rows. This changes the fixed-cardinality lottery in the manuscript. For both lotteries omissions_bound injects a missed ticket with one requested index into an edited ticket with the old cell value. two_selected uses two independent edits. paid_trials bounds a failure by total omission plus the union of selected-bin failures, in place of conditioning on the first selected bin. The rate is fixed before the earlier tuple, and the sample bins and depth threshold may depend on that tuple.

row_beats uses arbitrarily many distinct realized requests from cat_requests. bin_beats uses the target bins from mix_bins, the varying forward oracle and a uniform deadline estimate. Rival isolates reverse outputs other than the selected target. Their two-cell cost and the singleton estimate give bin_price. selected_failures applies the fair projection, and common_late supplies one internal cutoff for the finite target list. These estimates contradict category_adversary and mixed_adversary respectively.

## Reproduction and audit

Use the pinned Lean 4.35.0 and Mathlib environment with the retained public A.4.3 modules and FirstJump.Prescribed.Native on LEAN_PATH. From the package root, wm/check.sh compiles only the included new sources into a fresh directory, checks named heads and dependencies, verifies the expanded interface expressions and runs the kernel checker. The ordered module list is in that script. The source manuscript, dependency pins and import probes are in evidence/Pins.txt, Imports.sha256 and Smoke.txt. Source.sha256 and Objects.sha256 contain the incremental hashes from this workspace. Client.txt includes the named endpoint and axiom receipts. Kernel*.txt record the independent incremental replays.

This final private handoff also includes only the 111 new object files under build/CohenInternal. Check their hashes with `sha256sum -c wm/evidence/Objects.sha256` before adding the package's build directory to the warm LEAN_PATH. No compiled dependencies from prior work are included.
