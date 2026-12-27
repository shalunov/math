# §8.8.1 · Block comparison and the finite factors

The checked head is `IU881.Freeze.Block.observation_block_comparison`
in `src/IU881BlockComparison.lean`, Git blob
`2912532b6a5c24cab686dcce23af7e9b1c6df01e`. The premises are exactly
internal `AD M` and `obstructs p G B` for the original arbitrary
`IU823FO.Model`. The theorem gives a unique μ with its original
`NativeFair M μ` witness and `blockComparison` on these data. Its
observation is the least-live F and its conditional probabilities use
the original event kernel. All history lengths, times, label indices,
probability cuts, countable banks and full events belong to the model.
The external natural m only unrolls the fixed width of a digit.
The three simultaneous systems use widths 2, 4, 4 with prefix lengths
0, 0, 2 respectively.

The printed target is InvariantChoice.tex lines 1137–1170, with the
singleton analytic argument at lines 3489–3782 of shalunov/math
revision `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, Git blob
`2cc034353cd9a50c6549fd7924becdadce71f143`. The new comparison
addresses the change-of-observation proof, signed generator actions,
and the tagged displacements immediately before straightening.

## Scope boundary

The first open step is the **uniform spectral gap on the tape and tags**.
In the singleton setting one needs a common finite bound for the
variance of a coded profile on the fair tape times uniform nonzero
tags by the sum of its mean squared displacements under the actual
generators. In particular the bound must be independent of the
internal block depth of a profile constant on block cylinders.
`finite_factor_bound` controls the prefix and tag coordinates of a
finite profile by a common edge bound. It leaves open the nonconstant
2-adic frequency estimate, for which even a finite quotient requires
a bound uniform over all depths. Pointwise summability of
`motionLoss` does not imply summability of its expectations.

A concrete first instance uses each fixed system (l,m), an arbitrary
internal depth k and a model-coded unit-cut profile H on valid words
a of length start(l,m,k) and nonzero tags v of width m. The vertices
have the uniform law. For a generator with word map T.image and tag
map L, the edge value is squareChange of H(a,v) and
H(T.image(a),L(v)). The missing estimate bounds the mean of
squareChange between independent vertices by a fixed finite multiple
of the sum of mean edge values, uniformly in k and H. The finite
prefix and tag paths have lengths b and m+1. Their bound uses the
recursion C(0)=0 and C(n+1)=2(1+C(n)), with total factor
2(C(b)+C(m+1)) for a common edge bound on that finite factor alone.

The spectral estimate, straightening, the free and revealed tail
alternatives, eventual prediction, recovery, positive-core collision
and base decoding remain unproved here. This delta neither excludes
`IU881.Freeze.failureCode` nor proves `IU881.Printed`. The original
`printed_obligation` and downstream clients are unchanged.

## What the sources establish

* `IU881BlockLeaves` through `IU881BlockSeries` identify the finite
  tree with exactly the extending cylinder codes. Raw and marked block
  distributions divide child kernel mass by their own parent mass.
  A zero parent gives all zero child masses and the uniform block
  default. A posterior with zero raw history weight uses the original
  point mass at index zero. The finite tower, tested integrals, Bayes
  identity and weighted variance hold on the entire child alphabet.
  The model-time sum of expected energies telescopes between the
  original squared posterior means. The internal increasing-sum and
  Markov argument gives zero mass to overflow. First-hit tests and
  open envelopes bound failures of convergence along the block times.
  The common set covers all indices of a coded Borel partition.
  `refinement_series` sums the vector error over every child, using
  convergence of the realized label posterior to one.
* `IU881ShearMachine` through `IU881MotionLaw` give the oracle programs,
  carry and borrow, inverse, prefix action, and fair pushforward for
  the signed integral shears. Completed block lengths are cofinal.
  The two-child identity descends to intervening cylinder lengths
  before the same-code Borel uniqueness argument.
* `IU881MotionIndex` through `IU881MotionDistance` construct both
  ordered least-program partitions by the existing certified Borel
  index bank. The two labels need not coincide. On the common domain
  of readback, two-sided tests transfer under the same raw law.
  A strict rational separation forces zero mass on the corresponding
  rectangle. A single internally indexed bank removes these null
  rectangles. `agreement` holds for each complete child of the
  realized parent. `Motion.sum` reindexes the full finite sum by
  the inverse word permutation. `motion_series` applies the squared
  triangle inequality to the two refinement series.
* `IU881ShearDigits` through `IU881GeneratorCore` calculate the
  exact signed digit equation and affine action with prefix-dependent
  carry. Differences remove that carry. `tagGraph` gives an internal
  involution of the nonzero alphabet. `other_test` integrates the
  transformed prediction on the old raw history against every Borel
  observation test. `neighbor` is the actual child for the realized
  next letter plus a tag. `taggedPrice` has joint cut and threshold
  tables. `tag_readback` and `tag_series` give the tagged displacement
  identity and summability. `three_systems` forms one full Borel input
  set for every generator of all three printed systems.
* `IU881FiniteMoves` and `IU881FiniteBound` give paths of length at
  most m+1 on nonzero width-m tags and at most b on b-bit prefixes.
  The squared cut-distance estimate `finite_factor_bound` applies to
  all unit-cut profiles on their product. `IU881MotionPrograms` adds
  full oracle computability of the frozen translations, including
  infinite carries. `IU881TagMeasure` and `IU881TagAction` prove
  preservation of counting measure on nonzero tags times μ, and
  summability of the displacement summed over tags. Counting measure
  is used without division by the common finite cardinality.
* `IU881BlockLaws` and `IU881BlockComparison` assemble the tested
  laws, model-indexed martingale conclusions and generator comparisons.

## Frozen dependencies and original evidence

The toolchain is Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. `Platform.tsv` lists
925 platform pins. `Providers.tsv` lists 715 earlier proof modules
in order with public revisions, paths, Git blobs, source and object
SHA-256 and actual nominal imports. The first 671 records come from
the frozen ledger with Git blob `9f08be4a53a66499735710a2bab29ca0f899087c`.
The 44 imported comparison modules use the original order at
`6e34e316a0ec22ad8df8cf07bd77c67121736773` under
`invariants-and-universality/lean/preserved-codex/881-observation-comparison/`,
`run/source-order.tsv` blob `69f20ea4c622ec18ab395412d969351aa64931ca`.
The old audit module is outside the import chain. The direct import
is `IU881ObservationComparison` blob
`23679cd6eefaf7ed80520a47dfaad60c983d1a59`. Prior sources, objects
and receipts stay in place. Only the new modules were checked.

`Modules.txt` orders 42 mathematical modules and one audit module.
`run/source-order.tsv` binds their sources, objects and nominal imports.
Original strict and separate stock kernel logs in `run/receipts` bind
the input ledger and preceding order prefix. The compiler uses trust
zero, warnings as errors and autoImplicit off. The separate kernel
logs each name one new module. `IU881BlockAudit.strict` gives the
printed heads and axiom reports. `Heads.txt` and `named-axioms.txt`
cover 415 new declarations including 313 theorems. The only permitted
axioms are propext, Classical.choice and Quot.sound.

To verify the extracted evidence without invoking Lean, run

    sha256sum --check SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

For a separate build, use a fresh source directory without a run
directory. Supply IU881_SOURCES as a JSON mapping from provider group
to its flat source directory, IU881_MATH as the Mathlib source root,
and IU881_IMPORTS as the colon-separated absolute roots of the pinned
dependency objects. Use the pinned toolchain and bash check.sh.
The scripts check exact dependency bytes before and after the run.
The source archive includes hashes of the compiled objects. The
objects themselves remain in the original workspace.
