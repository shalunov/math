# Products, Theorem 6.3.1

This is a checked partial proof delta. There is no declaration named printed_products_6_3_1. The unproved goal is recorded only as the proposition IU631.ProductsSpec in src/IU631Scope.lean. No theorem assumes ProductsSpec.

## Sources and build

Choice-on-Quotients.tex is the canonical shalunov/math file from commit 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, blob 63ec319ed6295e03f9e68cec7e45691162bf90e3. See lines 205–233, 248–268, 293–316 and 337–376.

The 16 IU631*.lean files and two Check*.lean clients are new. Every other Lean file is a byte-identical public dependency. sources.tsv gives the shalunov/math commit, Git blob and original path of each dependency in build order. The transitive ZF interface and its imports are pinned at d395aff5f108e051d8d24cee511785c03e90b793. All six simultaneous thinning imports are pinned at b81b38564149a4bd1950db6a442eeae7b270c73e. donor634 contains the corresponding public build-order and raw kernel and axiom receipts. The receipt for the original owner includes that owner's audit client. Only the six source modules were needed here.

Use unmodified Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 and its matching manifest. packages.tsv records all upstream revisions. In the root of that built Mathlib checkout, with this unpacked directory elsewhere, run the following commands with the actual absolute paths.

    lake env bash /path/to/iu631/verify.sh
    lake env bash /path/to/iu631/verify-rows.sh

The scripts write build products in src and write their logs to receipts. Original compiler commands, source hashes, fresh client telescopes, axiom reports and kernel replay output are in receipts. The second run adds IU631Rows and CheckRows to the first run. The verifier needs leanchecker, git and sha256sum on PATH. SHA256SUMS covers the delivered bytes excluding itself.

## What was checked

* IU631Base, Code, Maps and Read build graph codes in IU823.TransitiveZF. Reals are precisely IU823.RealM M. A quotient element is the internal set of all eventually equal binary reals in M. The encoded ordinal is an element of the von Neumann ordinal in M. Fullness requires an internal injective function with exactly the prescribed range. MapOn requires an internal graph, unique values on the domain, and no other edges. The domain H uses strictly increasing presentations of n tags. TestCode stores their unordered set. The decoder takes positions with repetitions. readBack constructs the actual defaulted ordinal graph.
* IU631Pad and Scope prove oneBlockNecessity for every ordinal at least omega and every n at least three. Omega proves omegaCriterion independently by singleton codes.
* IU631Recipe and Positive prove positiveTransfer. This builds two internal graphs, one on sets and one on ordered tuples. For a given set with common full sections it proves coverage of every output, using a single fixed ternary graph and the given criterion. No choice of quotient representatives on the whole quotient is needed in the construction.
* IU631Mixed, Omit, Retain, Sequence, Discard and Transfer prove the ternary pattern analysis and internal reduction to the category and thinning inputs. discardSmall constructs a full subset of the retained tags by moving a definable countably keyed deletion into a column of an internal sequence. omitLabel proves the common label conclusion given the explicitly listed category facts. mixedTransfer uses the resulting small chart sections plus a jointly coded cover and internal thinning. ambientReceiver applies §6.3.4 unchanged. IU631Rows proves realizeCoded for a family of reductions whose bit relation belongs to M.

## Open dependencies

The public index was checked through a47f6ba20d168c0b130c73bb133063e26f76c918. No same-model §6.3.3 rectangle theorem or §6.3.2 fixed J receiver was available. The local Ternary predicate and the section argument in positiveTransfer describe where those results are needed. Neither is a replacement proof. The protected omega product equivalence and higher-arity tagged leaves were not imported or replayed. The omega witness, including its unordered version for general n, has not been derived.

At countable cofinality above omega, omitLabel still needs nontriviality, class nullity, the invariant zero-one intersection statement and both indicated well-ordered union statements. Unified needs simultaneous internal coding of the chosen chart covers. Realizes needs internal row construction. The public individual_reductions theorem gives no membership of the selected bit relation in M. Its ambient conclusion does not discharge that step. No theorem in this delta derives these inputs from IU823.AD. The final combination and endpoint remain open.
