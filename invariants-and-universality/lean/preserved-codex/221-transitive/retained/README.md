# InternalRHead — §2.2.1 checked partial

This archive gives 15 new Lean modules, their controller and source-bound receipts. It does **not** establish numbered coverage of §2.2.1.

## Mathematical boundary

The first missing implication has this Lean type.

```lean
∀ {M : IU823.U} (Z : IU823.TransitiveZF M),
  IU823.AD M → InternalRHead.InfiniteCapture Z
```

`HeadBoundary.lean` lines 95–99 define the remaining proposition. Lines 101–108 reduce the two conclusions to it. There is no inhabitant supplied for that proposition. The transitive-set-model interpretation comes from the [public §8.2.3 library](https://github.com/shalunov/math/tree/20c85d4946d403a572a096174cfb6f3b859b6839/invariants-and-universality/lean/preserved-codex/823-transitive). Neither model existence nor a transfer to arbitrary nontransitive models is established.

For an infinite model countable product, capture requires one finite F, fixed before the typical quantifier. Typically in r, some member of the actual output class must be in the conditional list on F. The filler tuple t ranges over model arrays with an independent typical quantifier of the same kind. `whole_class` proves the equivalence with simultaneous equality of all class members on a common typical set of fillers. The remaining work includes obtaining typical coded enumeration from the game outcomes, internal finite capture for those lists, and the zero–one upgrade for a fixed finite F. The game results alone supply neither a selector on a typical set nor a support.

## Printed crosswalk

[Least-Supports.tex, lines 220–246](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L220-L246) has Git blob `cc5914632bfe63be2cff27afa98e0d1dbfe70de7`. All new declaration names below are in `InternalRHead`.

* Lines 220–231. `HeadFunctions` constructs the full graph-coded function space in M. `HeadDegrees` codes the arbitrary partition, identifies its degree specialization with IU823.deg and projects the internal draw to the original actualDegree of MissingMass.join. `HeadTypical` uses internal codes for sequences of open sets. The fair code covers the exceptions with bounds 2^(-n). The category code supplies the dense open sets. The ambient semantics on extensions of these codes are proved in `fair_semantics` and `category_semantics`. `HeadValidity` gives equivalent test formulas using finite pattern counts and internal cylinder intersections. It makes no use of a probability distribution on the external subset of model reals.
* Lines 233–238. `finite_both` covers finite and empty I with no determinacy premise. `trace_iff_head` in HeadBoundary proves that a factor through original degrees on model arrays with an M-coded typicality witness has a total internal graph, and conversely. A general external conull or residual event need not supply such a witness.
* Line 240. `HeadLists` constructs a list with exactly the entire class as its range, for each class separately, from an internal injection on that fibre. It proves that the relation of all valid lists is coded. `HeadSelection` codes the alternating block game with a response bit on odd turns. `HeadBans` codes the fair game using paired bits and clopen bans with explicit dyadic budgets. `HeadJoint` proves surjectivity of row decoding, totality of the single-tape response relation, clopenness and the summed budget, then `internal_games` invokes IU823.AD on these payoff sets. The strategies and plays use IU823.Wins. No assertion of extraction of winning-side selectors is made.
* Lines 241–244. `entire` in HeadSplice gives the class identity for any nonempty conditional list. `finite_changes` handles genuine rowwise finite changes under the same base joins. The capture implication above is open.
* Lines 244–245. `HeadPatterns` and `HeadBranch` build a coded limit by least witnesses. `HeadCategory` constructs a model point in the two coded dense intersections. `HeadFair` uses compactness to turn the closed-set possibility test into a model predicate, then constructs a model point satisfying both fair codes. `common` combines the two cases. `of_capture` splices genuine internal arrays and uses that common filler to descend to the retained degrees. `graphDescent` constructs the total M-graph by separation, using the original function's value at a default input for unattained heads.

## Isolation and checks

The original ordinary declaration is `InvariantsUniversality.WholeHead.ls_cor_rhead` in module `WholeRHead`. It was left unchanged and its arms were not replayed. Its source SHA-256 is `d8da8e8e5aa5e5625ae0c4b33ddd71ae9b6b264b0ef9c15610baedf7bb4e8fc7` and its existing object SHA-256 is `bd0f3f96259b1bbd741cafde07dd6b1cbe4b60e909e5c85eb0316813abd62c97`. The 871 and 855 providers have overlapping nominal declarations. This independent model development uses only the 855 provider. It imports no 871, WholeRHead, WholeGame, WholeProbability or RHead. The old external result has an ambient premise about every subset of Baire space. Internal AD quantifies over plays and payoffs coded in M. Substituting the latter for the former would be unjustified.

`modules.tsv` is the exact dependency order, including all direct imports, Git blobs, source SHA-256 and object SHA-256. For its 55 public rows, the source path is relative to the shalunov/math repository at the revision in that row. The 15 delta rows are relative to the archive root. The only new top module needed is `HeadJoint`. The proof files are unchanged from compilation. `Audit.lean` is a separate controller. No old proof files or generated objects are embedded. Dependency materialization used 43 existing objects with authenticated source and 12 previously missing project objects. The public provenance tables are `providers.tsv` (Git `dce8c9a1704f923ca1840b7e9bb955534cafd9cc`) and `verified/source.sha256` (Git `2f36e921369c4d1ea3787a54f299d04f9a51173b`) under `invariants-and-universality/lean/preserved-codex/823-transitive`.

The checks used Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5`. The pinned lake manifest and lean-toolchain are included. With the public dependencies and art on LEAN_PATH, each new proof module M was compiled and separately checked by name.

```sh
lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "art/$M.olean" "$M.lean"
leanchecker -v "$M"
```

The independent stock checker used its standard replay of each changed module from its imported objects. `checks.tsv` binds both exit statuses and output logs to each changed source and object. Empty strict logs mean there were no diagnostics. The controller ran under the same three strict flags. `verification.txt` binds its source and output to the compiler revision. It ascribes the complete types of the conditional two-arm reduction and the trace equivalence. Its 314 constant checks allow only propext, Classical.choice and Quot.sound. It checks 18 direct proof dependencies and visits 32,163 reachable names to exclude FullHistoryNaturalAD, NaturalAD and RawTapeDeterminacy as proof dependencies. All 15 compiler invocations, all 15 named checker invocations and the controller exited zero. The results apply to this partial development only.

