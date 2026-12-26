# Corollary 9.2.4 · The degree of the example

The entry point in [src/IU924.lean](src/IU924.lean#L893) is

```lean
theorem IU924.printed_degree_of_example_9_2_4 :
    IU924.Witnessed IU924.fixedJ IU924.fixedL IU924.fixedT ∧
    IsClosed (IU922.N IU924.fixedT) ∧
    IU924.OriginalResult (IU922.N IU924.fixedT)
```

There are no premises. The example is fixed by the three successive choices in
lines 871–873 from `IU922.simultaneous_with_witnesses`. Its full original matrix
is retained in `Witnessed`. This choice only uses the §9.2.2 theorem. In particular
it does not depend on a coarsening, a field, a law sequence or a degree conclusion.
The final relation, projection and closed domain are `IU922.E`, `IU922.proj` and
`IU922.N` on those witnesses. [Printed.lean](Printed.lean) is a separate import
client that also type-checks the expanded clauses.

## Statement and proof crosswalk

The [printed source](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/effective.tex#L220-L252)
has label `inv:kwdegree`, Git blob `51c4186567f678aa8b2abd320b8cfb1ce8f03136`.
The files under `original/` are literal line ranges at that revision. The original
row convention is in InvariantChoice.tex lines 2031–2038 and the ideal formula
is in prime.tex lines 122–133.

* Lines 220–221 and 234–241. The row pairing is the existing homeomorphism
  `IU924Types.rowPresentation`. Theorems `flatten_F`, `mask_free` and
  `flatten_ext` convert the tail quantifiers, unboundedness in each physical
  column and the whole extension set exactly. The unchanged receiver supplies
  the reverse map via its section and free-coordinate construction. Theorems
  `domainEquiv`, `reductions_back` and `back_embedding` carry that map to the
  original closed domain. Its forward reduction is the original projection.
  `back_nonsmooth` carries back the obstruction to a measurable classifier.
* Lines 226–227 and 238–241. One continuous injective, measurable map on
  binary rows occurs before the quantifiers over both ideals in `sameEmbedding`.
  It preserves exactly the set of pairs (row, column) with a differing digit.
  The inner position is Nat.pair column slot. The comparison uses the literal
  `primeCompose` from the pinned ideal module. Every pair of bit ideals is
  allowed, so in particular every comparison of the printed construction is
  covered. `rowPull_F` identifies the original relation by reflexivity.
* Lines 222–225 and 241–244. `back_coarsenings` transports an arbitrary Borel
  coarsening on actual rows. It returns equivalence, Borel graph, exact
  pullback on N, singleton classes outside, lightface preservation and
  `choices`. `rowDelta` tests both polarities in the original finite-word
  convention after reading row bits by the recursive pairing. `db_iff`
  identifies that convention with the interleaved code.
* Lines 229–231 and 246–252. `qualifying` retains `Brief922.good` verbatim and
  permits a fixed uniformly hyperarithmetic sequence before the input
  quantifier. The law index and alternative can vary with the input.
  `good_iff`, `eff_of_uniform` and `uniform_of_eff` use the same strict mass
  cuts on cylinders with denominator b+1. `lifted_select` takes only the
  whole-field selectors of §9.2.2 and the ordinary selector off the coding
  range. `bind_example` invokes `IU924Types.of_presentation` once. The
  receiver already proves the mixture, the two largeness tests and the
  invariant splitting argument. `back_choices` uses the decoder on inputs,
  then the encoder on the selector argument. The output is unchanged.
  The resulting graph is `Brief922.delta`, with measurable selector,
  section membership, invariance and a single constant on the original N.

## Why every original code is retained

For a digit with unpair (l,u), H writes (1,u) if l=1. Otherwise it writes
(0,Nat.pair (l−1) u) using natural subtraction. Rank zero denotes l=0,
and a positive rank k denotes l=k+1. Thus even a digit with l≥2 is recovered.
`RH` holds on all of Baire space, `HR` on D, the binary-even subspace.
`transH` and `transR` compute n output digits from 2n input digits.
`recLift` tests the old predicate on every completely decoded prefix and
checks D independently. `lift_eq` proves H '' N = D ∩ R ⁻¹' N.
`proj_H` and `original_iff` commute with the original projection and relation.
The proof of `delta_pre` samples old tests at floor(n/2) on all tapes. This
works without any monotonicity of the old recursive predicate.

## Provenance and verification

Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with all package pins in
`lake-manifest.json`. The two direct imports, in order, are `IU924Receiver` and
`IU922`. The former is the original 110,173-byte file, SHA-256
`427fda63602cbd0b4b510e7e8af6161ca5b41dd5231a518f7cf1a6bb4bd7f93d`.
Its existing checked object and those of its three public dependencies were
reused. The provider's source archive was verified against SHA-256
`000cff24908e0eacb014b196b32730080521d6d698bb95d62855d55632764909`
and its [source order](https://github.com/shalunov/math/blob/92b9a32e2e128a06815719ddd8cb05c67257cca6/invariants-and-universality/lean/preserved-codex/922/source-order-922.tsv)
against `b2bfb048a1a681fda724a5cfe5a58752ad0787fe74c785d26e7e545814b40e35`.
The 151 reachable modules of that provider all matched the pinned public
sources and the recorded object hashes, including the one shared JPCube.
Only the 150 missing provider objects needed building. Four unrelated
provider modules were excluded. The public dependency pin is
`92b9a32e2e128a06815719ddd8cb05c67257cca6` in shalunov/math.

`order.tsv` identifies each of the 155 project modules in topological order
with its exact location, Git blob, source and compiled hashes and direct
imports. Two sources are bundled and 153 resolve from the public commit.
`stock.tsv` records the 4,785 imported stock modules. `receipts/Loaded.log`
is the import client's actual 4,940-name list. The archive contains no
compiled objects. The path names in the raw logs identify the original run.

`receipts/strict.log` records strict compilation and the separate named and
fresh Lean kernel checks. The latter starts with an empty kernel environment and replays safe,
nonpartial declarations from the module and its complete import closure.
`Audit.lean` enforces an allowlist for all safe declarations introduced by the
adapter, including the endpoint. See `receipts/Audit.log`, `receipts/Printed.log`
and `receipts/sorry.log`. Verification is local. No hosted verifier is claimed.

## Replay

Use Linux x86-64 with the pinned Lean release, Lake, Python 3 and Git. Set
IU_MATH to a local clone of https://github.com/shalunov/math containing
the public pin. Run from the extracted package.

```sh
sha256sum -c SHA256SUMS
IU_MATH=/path/to/math bash replay.sh
```

The script checks the public sources using git show, uses the pinned Lake
project and builds in a new directory. To use a prepared exact Lake project
set IU_PROJECT to its root. It must match all three included toolchain and
manifest files. The verifier checks object bytes as well as source bytes.
The original run used the prepared project and verified the dependency
selection against the actual checked objects. The replay script is provided
for a clean build from the source pins.

### Public source release

All Lean source bytes, archived print excerpts, manifest inventories and exact terminal expanded and fresh-kernel transcripts are retained. Compiler/diagnostic transcripts with private execution paths are explicitly marked path-elided and give their original digests. `SHA256SUMS` checks this public source release; none of the checked proof sources were modified. Numbered coverage refers to the theorem above on the single original §9.2.2 example.
