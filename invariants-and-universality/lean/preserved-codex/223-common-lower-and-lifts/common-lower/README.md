# §2.2.3 · Common lower degrees

**Conditional formalization for arbitrary membership models. The numbered corollary remains open.**

## Source and environment

The printed source is [Least-Supports.tex, lines 301–338](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L301-L338), label ls:cor:rnerve. Lines 220–231 fix the background and fair joined inputs. The file has Git blob cc5914632bfe63be2cff27afa98e0d1dbfe70de7 and SHA-256 e8713a298b21f8bfe067c45a70343110b7a43129101b2a67472d14fdea3e41c2.

The [public coverage snapshot](https://github.com/shalunov/math/blob/1c0e64a049f92c85189bf3eb685820ef40514e41/invariants-and-universality/lean/Recent-coverage.md) has Git blob 363e4a1223c9c3e66b9ac73fda0996d377dfc2fb. The public shalunov/math source paths in providers.tsv and upstream/records.tsv refer to that revision. The original ordinary graph coupling and transitive-model developments remain separate and unchanged. This proof uses the internal carrier of the public §2.2.2 development.

The checked environment used stock Lean 4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc, with repository Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679. There is no Mathlib import. All 51 project dependencies are present in lib. Outside the included Lean files the only explicit import is stock Lean. No previous private archive is required.

## What Lean checks

The two principal theorems are in src/RN223Scope.lean. Their exact types appear at lines 1829 and 1843 of receipts/RN223Audit.strict. That client also prints all new definitions, the underlying model, AD and the open inputs.

* IU223FO.common_lower_of_readers uses the model's AD, Sections, internally countable I and J, arbitrary internal output graphs and actual singleton readers for this sample. It yields the common-lower pattern, recovery from equal laws, both directions of pair independence and joint independence from pairwise independence for independent copies, with the representative comparisons below.
* IU223FO.common_lower_of_inputs obtains the support graph through IU222FO.singleton_reader and identifies it with the rows whose independent resampling has positive probability of changing the output. It uses the original §2.2.2 inputs listed below. The finite branch discharges capture_finite. The fixed parameter a is unrestricted, so every internal row array is covered.

IU223FO.common_lower_criterion uses one typical set simultaneously for all nonempty internally finite subfamilies. C uses Positive, defined by failure of Null for the dyadic budget. All internal scales, support lists and program lengths may be nonstandard. The argument lowers the finite set of frozen coordinates of a possible lower real one row at a time. A second output omitting that row supplies the countable cone needed for the removal. The converse uses diffuseness of the joined input. The resulting test is an event of the entire degree vector. IU223FO.same_nerve transports it under literal equality of the internal law objects, including comparisons across different input lists.

The law object collects full internal events. IU223FO.vector_zero_one and IU223FO.product_zero_one show the full or null alternative under the explicit ZeroOne input. PairLaw tests every internal ordered-pair event. JointLaw compares every internal vector event against independent copies on disjoint sets of fair coordinates. The injection in IU223FO.assembled assigns each row to its unique using output. No assertion about measurability of external subsets is used.

The raw samplers in this component are internal maps of fair arrays to reals. Matches requires only agreement of the marginal full degree events. IU223FO.pair_with_iff allows separate countable sources on the two sides. IU223FO.finite_switch permits internally finite substitutions even in a test observing a countable vector. IU223FO.finite_lifts covers all alternatives of that form on a finite family. IU223FO.all_presentations covers any countable family of representatives agreeing almost surely on the same draw. IU223FO.cofinite_lifts also allows finitely many exceptions with only marginal agreement. IU223FO.histories and IU223FO.extend_histories give internal countability of finite supporting histories under finitely many degrees and simultaneous next-degree witnesses for all positive sections indexed by them.

## Missing joins

1. The first unresolved analytic input is IU222FO.Sections M, defined in lib/IU222Sections.lean. For every internally countable index set, complementary split and coded event, whole-product typicality must be equivalent to iterated typicality after the actual splice. This is required for the same dyadic law. The published nonnullity and countable intersection results supply full and simultaneous only. A normalized completed law with the required dyadic agreement remains to be connected.
2. Reader existence also requires IU223FO.ZeroOne M (the original FairFacts.zero_one type), IU222FO.FiniteSlices M and, on infinite input, IU222FO.CaptureFor M I. The results quantify over the same IU823FO.Model and its internal AD.
3. There is no construction of local raw representatives for all outputs, or of arbitrary representing probability spaces as the sampled laws here. The step for positive sections does not yet give infinite continuation and closed readback for simultaneous substitution of countably many arbitrary marginal matches. No unrestricted countable-product determination by finite marginals is assumed.

## File order and checks

manifest.tsv is the complete dependency order. It gives direct imports, Git blob, SHA-256, source length, object digest and original log paths. PUBLIC-ORDER.tsv is the unchanged 50-provider source manifest at preserved-codex/222-native-internal-law, blob 0f36131a1b09ca16d1648893252e7c7e65f86818. providers.tsv adds IU222InternalLaw, blob 1509cf1a233fdc86c20cf40de91561b8d022e186. The earlier 28 and 22 source bindings and original upstream reports are under upstream. The first 28 were pinned by the public §8.2.3 chain at c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32. The public §2.2.2 support source package identified in the original provider README is at 8ef7fb3dcede0bc531c2ae39ce079999b771f1c4. The local provider build recorded hashes in checks, under stock trust zero. Unmodified IU823Scope issued two unused-variable warnings. Strict new-module receipts are separate.

order.txt lists the 15 new modules in source order, followed for verification by RN223Audit. verify-one.sh records the exact per-module commands. The new modules and audit were each compiled with trust zero, warnings as errors and automatic implicit variables disabled. Each received an independent named leanchecker invocation. The original strict and kernel receipts bind the same source and object hashes. The audit checked the names and axioms of all 158 explicit new declarations plus four published inputs. receipts/named-axioms.txt contains the corresponding verbatim result lines. Only propext, Classical.choice and Quot.sound occur. This says nothing about discharging explicit mathematical hypotheses.

For a read-only integrity check after extraction run `python3 verify.py` without optimization. It compares source, import, receipt, manifest and axiom records without invoking Lean. SHA256SUMS covers every other archived member. Compiled objects are identified by hash and excluded from this source package.
