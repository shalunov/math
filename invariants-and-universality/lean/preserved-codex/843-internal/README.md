# Bounding on a set of full classes · Lemma 8.4.3

Import `Endpoint843` for `IU843FO.printed_bounding_8_4_3.{u}`. The theorem starts at line 99. `Audit843.lean` checks a second, expanded type ascription. The public [standing conventions](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L337-L355) and [lemma and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L432-L540) are in InvariantChoice.tex, Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`, label `cmp:lem:posbound`. The statement itself occupies lines 459–464.

Given the original open-square test hypothesis, every continuous map from any internal subspace of Cantor space to Baire space admits a single internal eventual bound outside a set whose quotient image has measure zero.

## Scope of the declaration

* The universe is arbitrary. `IU823FO.Model` carries the ZF axioms and the two formula schemes. `IU823FO.AD` applies to every internal payoff. The indices of histories, digits, codes, budgets and sequences are model naturals, which may be externally nonstandard.
* `C M` is the power set of the model's omega. The standing fair probability is a universally quantified Borel probability graph with the specified mass on each cylinder at every internal length. The proof derives the finite union formula by internal induction and completes the law under AD. It requires neither an all-subsets fair law as input nor a sampler or a representation certificate. This theorem makes no model-existence or independent measure-existence claim. The separate §8.2.2 existence theorem targets a different nominal language, binary graph space and cut interface. No identification with that provider is postulated.
* The internal onto graph q is arbitrary. Each fiber has its own injection into omega. There is no regularity condition on q and no enumeration parameter shared by different classes. The law τ is given on all internal subsets of Y. In the §8.4.2 language disjoint additivity and continuity from below express countable additivity.
* `RawTest` uses every sequence of product-open sets on the positive internal indices. For each representative the horizontal mass is at most 2^(-n). `section_open` proves these sections Borel. The square-open definition uses one common prefix length, equivalent to the two lengths by taking an internal upper bound. `NoRawHit` supplies a null exceptional set per test. The input law is Borel so this is a Borel null cover. `transport_raw` uses completion brackets when returning to graph tapes. The conclusion unpacks to a graph H on omega, its set D of failures of eventual domination in A, the exact image J = q[D], and the entry τ(J) = 0. The bound argument works even without using continuity once the internal graph g is given.

## Proof dependencies and route

1. `Model843`, `Play843`, `Host843`, `Slots843` and `Turns843` translate ZF schemes and full game strategies on the same membership relation. `Domains843` through `Represent843` transport the characteristic-function isomorphism, quotient, law, dyadic budgets, open sets, sections and null exceptions. The public §8.4.4 positive-part theorem is applied to the transported law. Its sparse-game proof is imported intact.
2. `IU843FO.comparisons` in `Transfer843` uses the actual §8.4.2 theorem. `Remainder843` subtracts the greatest represented sublaw. `Divide843` through `Normalize843` take the internal supremum of its remainder's rational subprobability multiples, proving total mass one in the positive case. A fixed positive integral fraction is dominated by the remainder. A positive represented part of that probability could be scaled down and added back, contradicting greatestness. `no_raw_hit_represents` concludes that τ itself is represented.
3. `Lex843` through `Borel843` construct a quantile map from fair tapes. Strict tests on the upper masses of lexicographic prefix intervals form open sets of exactly the requested masses. The nested target intervals determine consistent bits. The exceptional maximal rank is sent to the zero path. The exact preimages are Borel and have the required cylinder masses, also in the presence of atoms. `sample_borel_probability` proves the completed-event equivalence by cylinder determination.
4. `Fibre843` and `Code843` form a total internal relation by taking finite maxima for one fiber at a time. A separator in each binary row encodes a natural. `Selection843` invokes the public §8.2.1 selector on that same coded relation. Its returned bit reader identifies the digit events. `Uniform843`, `Fair843` and `Cover843` convert the internal dyadic open certificate to a genuinely null set.
5. `Events843` through `Quant843` use continuity from above, least thresholds and Replacement. The tail budgets are 1/(n+1) − 1/(n+2). The internal limsup is null. `image_null` transfers the estimate through the sampler and q to the entire image of the bad set.

All new Lean code is here. No private dependency, frozen ordinary proof, compiled object, generated axiom or external theorem premise is required.

## Reproduction

Use stock Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with its pinned packages. The only direct stock imports are Lean, Mathlib.ModelTheory.Definability (blob `1d24d4571dc827a98380c5bb622d9f96fa53f60e`) and Mathlib.ModelTheory.Semantics (blob `d682194262f2de65285dd46c07e62f8d13eb6617`).

All 272 dependency paths and Git blobs were also matched to one [public checkout](https://github.com/shalunov/math/tree/5006e39002303875a5f70bd73b8f23f06cff004d/invariants-and-universality/lean/preserved-codex). The exact source pins used for the original build are in `providers.tsv`, together with the SHA-256 of each source and the original compiled object. These object hashes identify that run and may depend on the build path. The public subset consists of 22 modules through the §8.2.3 host and codes, 33 through J821Paste, 91 through IURawComparisons842, and 126 through IU844PosPart. The §8.4.2 import order agrees with the first 91 entries in the §8.4.4 table.

| Provider | Git blob |
|---|---|
| CohenModel | cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9 |
| IU823Sem | cbe1f725be043e444e5f16257b3625948aee1e46 |
| 823/source-order.tsv | 9270c081e2de74ccde3efc75c7830d348cc6d91c |
| J821Paste | d58daf94d603b513e5a68b29d0276fdde201d67e |
| IURawComparisons842 | 8e79448559c77236577afa993239c7d4b8999a0a |
| IU844PosPart | 48e06e9dafc2377151733b845e24ec6f9b7e896b |
| 842-internal/checks/Kernel.lean | 581a5c5d2d6cb11992d9aa5bf592b569f0c14e13 |

From this directory, with PUBLIC set to that checkout root and MATHLIB to a prepared Mathlib checkout, use an absolute LEAN_PATH for the stock libraries. The first two commands check this delivery without compiling anything.

```bash
sha256sum -c SHA256SUMS
python3 check_receipts.py
export BUILD="$(mktemp -d)"
export EXTRA="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
export KERNEL="$PUBLIC/invariants-and-universality/lean/preserved-codex/842-internal/checks/Kernel.lean"
python3 providers.py "$PUBLIC" --compile
bash strict.sh > "$BUILD/strict.log"
bash verify.sh
```

`providers.py` also accepts a source-only check by omitting `--compile`. `modules.txt` orders the delta. `delta.tsv` records source SHA-256 and direct imports. `declarations.tsv` lists all explicit declarations and line numbers. The clean strict compilation was run in two batches with the endpoint last, using the same output directory. `receipts/strict.log` includes both commands' version headers, module exits and object hashes. `receipts/Audit843.log` records the checked type ascription and expanded definitions. `receipts/Axioms843.log` covers all 245 declarations. `receipts/kernel.log` reports the fresh stock kernel check on the 6,567 reachable declarations and checks the exact types, proofs and universe parameters of all 178 named theorems. Only propext, Classical.choice and Quot.sound occur.
