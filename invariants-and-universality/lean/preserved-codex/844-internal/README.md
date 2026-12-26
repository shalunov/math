# §8.4.4 · Existence of a represented part

Import `IU844PosPart`. The public theorem in this delta is
`IU844.printed_internal_positive_part_8_4_4.{u}`.
It has the exact type `IU844.Statement.{u}` fixed in `IU844Statement`.
The interface, consumer and join are in the same universe. Neither compact avoidance nor finite minimax is an additional hypothesis.

```lean
import IU844PosPart
open IU844
universe u

#check (printed_internal_positive_part_8_4_4.{u} : Statement.{u})
#print axioms printed_internal_positive_part_8_4_4
```

The expanded binder is

```lean
∀ (M : Type u) [L.Structure M], ZF M → ∀ w : M, Omega w → AD w →
  ∀ c : M, Cantor w c → ∀ coin : M, Fair w c coin →
    ∀ Y q : M, CountableQuotient w c Y q →
      ∀ τ : M, FullProbability w Y τ → RawZero w c coin q τ →
        HasPart w c Y q τ
```

## Source and dependencies

* [Printed statement and proof, lines 542–580](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L542-L580), label `cmp:lem:pospart`. The same file supplies the standing conventions at 340–352, the raw-zero hypothesis at 440–446 and the sparse argument at 459–539. Its Git blob is `2cc034353cd9a50c6549fd7924becdadce71f143`.
* Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Stock Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The project imports `Mathlib.ModelTheory.Definability` and the donor imports `Mathlib.ModelTheory.Semantics`.
* [Published §8.4.2 source](https://github.com/shalunov/math/tree/47ebf89c88f86452c8d100e0789acd7e1e98ebff/invariants-and-universality/lean/preserved-codex/842-internal) at immutable commit `47ebf89c88f86452c8d100e0789acd7e1e98ebff`. This newer public dependency supplies the exact second projection of `IU842.printed_internal_raw_comparisons_8_4_2` and its separate kernel checker. The older public project pin `c8d7e682408dd48e43a24a49ef3981f61e7d7392` supplies no project-local Lean input. No private dependency or precompiled object is needed.
* The full import order is in `imports.tsv`. Each row gives a module, source SHA-256 and direct imports. Its first 91 rows reproduce the public donor's `checks/order.tsv`. The 111 independent §8.4.4 modules in `consumer.tsv` start with the statement language. The 15 modules in `bridge.tsv` connect them to the published source and end in `IU844PosPart`. This delta includes all 126 new source modules. The published 91 are referenced by pin and checksum.

## Semantics

`IU844Language` fixes the actual membership relation and the ZF schemes with formula parameters. Internal graphs, ordered pairs and sequences use objects of that one structure. AD quantifies over every internal payoff on integer plays, using strategies on all internal finite histories. The structure may be ill-founded and its natural numbers may be nonstandard. The theorem assumes a structure satisfying the displayed axioms and makes no model-existence claim.

`IU844Law` uses nonnegative rational cuts with all presentations, disjoint additivity and continuity from below for internal increasing sequences. `FullLaw` requires a graph on the model's entire powerset. `Represented` requires a finite raw Borel law with inner and outer Borel sets having exactly the designated value for every inverse image. `HasPart` requires positive total mass and domination on every internal event. A countable nonempty fiber is expressed by a sequence with exactly that range. There is no uniform choice of enumerations and no definability constraint on the quotient map.

`IU844Statement` quantifies over graphs on the positive internal indices. Each test level is open in the product and every horizontal section costs at most its exact dyadic budget. For each test an exceptional Borel null set of raw tapes suffices. Every remaining tape's entire intersection section has quotient image of mass zero.

## Proof map

1. `Wins.not_first` uses full dyadic clopen lottery tables with strict miss threshold 2^(-n-2). The sampler reads fresh fair coordinates. Bounds for the horizontal sections follow from finite prefix injections, then a geometric union estimate gives the required test. This avoids product integration on the quotient.
2. `finite_matrix` proves the alternative on all internal finite binary word sets. A multiplicative-weights argument constructs an empirical distribution if no strict legal offer exists. The weights count subsets of earlier hit positions. A recursive split into saturated prefix classes rounds that distribution to a binary sampler. Output digit k needs only 2k+3 input digits. The attainable dual miss bound is 2^(-n-6), uniform over every family and depth. This is a proof variant of the printed finite minimax step. The strict lottery threshold stays 2^(-n-2). Compact avoidance is used with the same smaller positive dyadic as the dual bound, which gives the strict contradiction needed for elicitation. The final theorem has no quantitative relaxation.
3. `Reader.atomicPrice` uses compactness of internal binary codes of those samplers. Their continuous decoding and pushforward of the fair law give a single countably additive Borel probability, including coherence across cylinder levels.
4. Compact choices use internal real codes and determinacy. `AD.boundRead` proves the particular sparse bound needed for the least separation lengths. It uses a game with repeated prefix labels on successive intervals. A binary tree of paused histories makes jumps beyond earlier endpoints. Every value above the constructed bound is either matched or lies in an interval reserved for a unique branch prefix. Each incidence has a horizontal section inside one cylinder of length n+1. Two open tail tests give smallness of the exceptional set. This argument uses neither a representative enumeration nor an external boundedness theorem.
5. `Protected.defeats` elicits the indicated clopen hull at every step. Distinct prefix codes escape each internal finite bound, so the limsup is small. `consumer` combines the two strategy contradictions.
6. `IU844Link` through `IU844QuotIso` translate the actual published §8.4.2 objects. Formula relabeling supplies its ZF schemes. Interleaving gives the paired full-history game. The arithmetic, order, sums, unit and probability laws agree on the very same cuts. A checked internal homeomorphism between subsets of omega and binary functions transports Borel laws in both directions, compact covers, the quotient and the equal-value completion sandwiches. The countable-fiber injection uses least indices of a single fiber enumeration. `clause842` takes the second projection of the published endpoint with κ equal to τ. The final proof is `consumer clause842`.

## Replay

With the pinned Lean binaries on PATH, give the script the stock Mathlib checkout, the stock Lake library path and the public donor directory. Paths in the library path should be absolute. For example, from this directory one can run

```bash
stock="$(cd "$MATHLIB_DIR" && lake env printenv LEAN_PATH)"
bash replay.sh "$MATHLIB_DIR" "$stock" "$PUBLIC_842_DIR"
```

`PUBLIC_842_DIR` is the directory ending in `preserved-codex/842-internal` at the commit above. The script checks the pins and source hashes, uses a fresh build directory, compiles the two independent branches and their join, and runs `check.sh`. The receipt records those stages. The proofs use trust zero, warning errors and disabled automatic implicits. The public `checks/Kernel.lean` builds an empty kernel environment, follows the dependency closure, rejects unsafe or partial dependencies and nonstandard axioms, and compares proof terms, types and universe parameters at all named theorem roots. `Audit844.lean` also checks the frozen type and prints the definition bodies, theorem heads and axiom reports. The manifest generator is optional and takes the same public donor directory as its argument.

### Public receipt files

`receipt/import.log` is the exact final expanded endpoint and axiom output. `receipt/strict-public.log` retains the producer compiler transcript with private machine paths elided. `receipt/audit-public-summary.txt` gives selected original named-kernel output, verification totals, and the full original audit log's digest. Full original large audit output is not included in this source release. No proof sources were changed for publication.
