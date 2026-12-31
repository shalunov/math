# Hidden-base recovery in arbitrary internal models

Private partial transfer of the Cohen Theorem 1.2 proof to the retained monograph interface. The complete ordinary theorem is in the independent CohenForward.Theorem archive at 6bfeb78a8d9d26b72db17b1ea8b95a1206c8fe0d, SHA256 79f66e62a674e3746c935b35aa9d2a4e07a1e3904f6c67a668a2a58237c4352e. The two developments use different native objects.

## Checked endpoint

```lean
import CohenInternal.Selection
#check CohenInternal.double_jump_bound
#check CohenInternal.positive_recovery
#check CohenInternal.crossing_price
#check CohenInternal.failure_low
#check CohenInternal.low_iff
#check CohenInternal.tailSmallPC
#check CohenInternal.requests_price
#check CohenInternal.closed_price
#check CohenInternal.committed_cover
#check CohenInternal.reverse_blank
#check CohenInternal.first_effective
#check CohenInternal.reverse_first
```

The source works over every IU823FO.Model without a standardness assumption or any extra choice or determinacy hypothesis on the model. All times, prefix lengths, candidate words, exponents, test codes, tape programs and jumps belong to the model. Statement.lean checks the expanded weak comparison with all quantifiers and both factors of two.

* Deadline and Simulation use increasing stage counts and an internal finite error word to prove that whenever B is computable from V joined to s and s is random relative to the second jump of V, the second jump of V joined to B is computable from B joined to the second jump of V. The inner expression is the second jump of the whole join.
* Shares, Effective and Recovery give a two-jump search for positive paths via the least dyadic exponent attained eventually at every depth. The first-output program is e and the second is d, both on input V joined to a sample. The counts include partial outputs with distinct completion times. At each depth k a share compares the first-output lower cut to the joint lower cut scaled by 2^l. The proof splits competing guesses and isolates the path by one prefix.
* Counter through Stability replace the real-valued convergence step needed for this implication by a direct internal upcrossing estimate. At each prefix the counter buys when the share at exponent l+1 fails and sells when the share at exponent l holds. The stage events have an actual V-double-jump open code. For n sales the stage bound is 2^-n, proved by internal backward induction on the output tree. Sibling estimates may have different deadlines. A realized first output and randomness bound the counter. Its eventual stability converts arbitrarily late low values to eventual low values. This proves failure_low for every second program d, even without a totality assumption on that program.
* Low gives the explicit existential-universal-existential form of L with an oracle-computable matrix. The weak upper comparison is made directly on dyadic lower cuts. It suffices for the quantitative bounds and avoids a rounding choice at equality.
* Incidence proves the model's exact finite reverse charge for unique requests varying by a length-k first prefix, including different requested lengths and partial outputs. The proof applies to every internally definable event local at its deadline inside that request event.

* Compact, Separate and Closed use the existing bounded_stage on both tape coordinates to separate all incompatible answers on a finite batch of closed classes. Runs on a whole output may be arbitrary. For a sufficiently long common first prefix and a common deadline, every surviving tape has a unique answer and satisfies the weak ratio bound. The price estimate applies to this whole batch.
* Cover, Patch and Avoid give the quantitative passage to countable unions of intersections of opens. Uniform V-computable open rows are restricted to jump-closed classes via deadlines with finite corrections on every V-jump-random tape. Another jump gives clopen enlargements and the geometric error price. The tests are genuine Stages relative to the second jump of V.
* Pull, Challenge and Reverse use arbitrary partial first and second programs, from tape z joined to V in the order join V z. The graph picked P n B w means that for some internal a, every internal r has a stage t with P (cp n (cp w (cp a r))) t B. Theorem challenge_iff verifies the entire pullback as a countable union of intersections of open rows. Theorem committed_cover gives summed cost at level n at most 2^-n, using 2^(-n-j-2) per original comparison to leave room for enlargement. Theorem reverse_blank applies to any single-valued graph coded by Stages at the blank oracle and restores the exact 2^(-n-j-1) comparison by shifting the selection before constructing the test. Statement.lean checks this theorem with its graph and comparison expanded.

* First and Selection construct the first-success graph for any candidate relation of the same existential-universal-existential form. A single internally finite table witnesses the rejection of every smaller pair. Theorems chosen_passes, first_exists, chooseFirst.single and first_effective prove validity, existence, uniqueness and effectivity. Theorem reverse_first applies without a single-valuedness assumption on the supplied relation. Its expanded statement is checked separately.

This checkpoint leaves open the internal section-measure and category projection that produces the forward candidate relation, localization, limsup and assembly. It does not state the full internal Theorem 1.2 or printed 8.11.5.

## Checks

The private dependency is LeastPredecessor.Internal.Bridge at ef66e9246988fba46cf3f59b9b9ca40d0d7f117a, Library libfile_fde3_f-6b5edf6f30308191bee11cfb715f3007_fa1034bbb71c8191aec2dd5ca12f91bd, SHA256 a06a06f5effea4a5456731354f39a4bcecd3140bf71950e8712e61ab9582682e. Set INTERNAL_UPPER to its directory. Use its usual FJROOT or UPPER_MINIMA and UPPER_RR paths for the warm objects. Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, public monograph A.4.3 770747973d3b438194ff8a0ca5c55c2ee43d281f. The model files require no Mathlib imports. Author archive SHA256 and relevant TeX hashes appear in evidence/Pins.txt.

Run bash check.sh for the source, dependency digests, object, literal statement and named axiom checks. Run bash check.sh --named for the additional named kernel replay. This checkpoint includes all 24 new compiled objects, all 177 theorem checks and the named replay log. No old dependency is rebuilt.
