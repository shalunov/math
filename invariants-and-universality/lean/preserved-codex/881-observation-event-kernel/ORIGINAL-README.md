# §8.8.1 · A Borel kernel for one observation

The endpoint is `IU881.Freeze.observation_event_kernel` in
`src/IU881EventKernel.lean`. This is a prerequisite for the argument about
changing observations in `InvariantChoice.tex`, lines 3490–3524, at
shalunov/math `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, Git blob
`2cc034353cd9a50c6549fd7924becdadce71f143`.

## What is checked

The only hypotheses are AD M and the original obstruction in an arbitrary
IU823FO.Model. For the unique NativeFair graph μ, the original observation F
and its pushforward observedMass, the theorem gives an internal graph
kernelGraph sending each name y to a Borel probability K_y on the model's
raw tape. All Borel events are in the original ActualBorel domain.

There is one internal Borel set kernelNames of full observedMass. Its
pullback has full μ-mass. On it every y is lawful, the root density
equals one, and for every internal depth n and tape x,

    K_y(TapeCylinder M n x) = historyQ d (Cyl x n) y.

The theorem also gives the identity on inputCell for every valid word.
Outside kernelNames, K_y is the unchanged μ. For every raw Borel A,
the function y ↦ K_y(A) satisfies CutRails. The internal graph kernelTable
indexes its Borel threshold sets by A and the rational code, with the
literal membership equivalence for each name.

This result establishes the laws and measurability. The posterior integral
identity for general raw events is a separate obligation. The obstruction
remains a hypothesis. There is no claim of the change-of-observation
lemma or the whole numbered result.

## Construction and proof

1. IU881RootTest and IU881KernelNames use the length-zero input cylinder
   on every Borel name test. On a test where the root is at most a positive
   rational q below one, the tested mass is at most q times itself.
   Bounded multiplication cancellation forces zero. The internal union of
   the deficiency tests is null. Intersecting the complement with the
   previously checked lawful names gives kernelNames.
2. IU881NameWeights reads the original historyQ on the actual WeightDomain.
   TapePrefix gives equality of word codes. ChildTape has the child word
   obtained by extend. The original historySets supplies child additivity.
   IU881KernelGraph uses the checked numerical_additive, projective_clopen_content
   and actual_borel_probability theorems. It proves the dependence on the
   name via vClopenMassParam, vOuterCandidate and graph membership.
3. IU881KernelRails uses internal quantification over rational codes for
   the class readableEvents. The cylinder tests use history_rails on the
   full set and the fixed fair law elsewhere. IU881KernelDifference
   identifies a strict difference test by a comparison of sums, using
   disjoint additivity and bounded_cut_cancel.
4. IU881KernelPartial proves Borel tests of finite sums by internal
   induction. IU881KernelUnion constructs the increasing coded roster of
   these tests. Its union is the exact threshold event for a disjoint
   roster, by countable cut additivity. IU881KernelSigma applies
   sigma_preserves to the internal class defined by cylinder intersections.
   The whole-tape cylinder then retrieves the original event.
5. IU881KernelTests packages the tests as one internal table.
   IU881EventKernel identifies the fair graphs from the two prior
   readbacks by native_fair_unique and assembles the result.

## Frozen source and checking records

The single direct upstream import is IU881NextBit, Git blob
`7f404ae0ff620aa44343c7b230b56b4c2139ab17` at shalunov/math
`11cd87e904fa6bb0fc6bb03a235f9206fd6d0648`. The corresponding
`invariants-and-universality/lean/preserved-codex/881-observation-history-next-bit/run/source-order.tsv`
has Git blob `bf0a1000e69e3d89da19f1820a17181f91eb45fc`.
The checked IU881RailEvents and IU881BorelReadback blobs are
`5c4d78c9b93533748f7011528ab43a5f46f01bce` and
`d6b656b6379d6d9e19c3ca00da423231659bc9d4` respectively.

Providers.tsv lists the 402 frozen proof modules in import order with
revisions, paths, Git blobs, source and object SHA-256 digests and direct
imports. Platform.tsv records 925 modules from Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and its packages. The
frozen sources and objects were hash-checked before and after the new
checks. The archive omits the frozen sources and compiled objects.

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` checked the
11 proof modules and one audit module with trust zero, warnings as errors
and auto-implicit parameters disabled. Each has its own named stock
leanchecker receipt. The audit covers 63 theorems and 18 definitions.
The endpoint uses only propext, Classical.choice and Quot.sound.

The original logs are in run/receipts. Each strict and kernel record
binds the module source, compiled object, run/inputs.sha256 and the
preceding prefix of run/source-order.tsv. IU881KernelAudit.strict
contains the expanded definitions and named checks. named-axioms.txt
indexes the axiom reports. Inspect the archive from its extracted
root without invoking Lean using these commands.

    sha256sum -c SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

The original check.sh records the fresh-check procedure. It expects a
directory without a run tree, the pinned toolchain, IU881_SOURCES as a
JSON mapping from provider groups to flat source directories, IU881_MATH
as the Mathlib root, and IU881_IMPORTS as the colon-separated absolute
search path for the pinned objects.
