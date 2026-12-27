# Theorem 10.8.4 · Reverse inclusion over one random ground

The checked endpoint is IU1084.Final.reverse_inclusion_over_one_random_ground
in IU1084Final.lean, line 683. Its only hypotheses are the actual Ground M
and independent Bridge.One hM A and Bridge.One hM B. The old conditional
consumer is applied to two newly proved terms in this file.

Source Git blob 851aa5cf68db0702cfaf3405a7d37d6dab1ca6af
Source SHA-256 04d79f9b77aeaca682900d4f7b67b97bb3c0106b09bd35eae034986a3c3db087
Object SHA-256 7a899ac163e5e6404985a6f5ccd5b322ab89251dc9ba5d49aa824240d67f1551
Provider order SHA-256 cb425beb3fe9c44ab4b93935b48e38220e6ee3cdad709bc940bbd0bcbae948cf
Provider order Git blob 3ff081a8abefa5bec958cf1c1e447a6246fd618c

## Exact print and import order

The printed statement and proof are in shalunov/math revision
6fcbf322f7427c66d562949b1380a8b2cf5c36c9 at
invariants-and-universality/Source/iu-viii-main-random.tex, lines 151–211.
The Git blob is 407a7c8caa40765519f93417a85f9d04fcb486b2.
Use Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

Use providers.tsv in file order. Each of 183 public modules has its repository
revision, path, Git blob, source SHA-256, object SHA-256 and ordered imports.
The final three rows name the public scoped, law and bridge sources at
c45afcbbe602389da18657f8195c7758edfd61d8, originally released at
1c0e64a049f92c85189bf3eb685820ef40514e41. The file public-order.tsv is the exact upstream 182-row providers.tsv
from invariants-and-universality/lean/preserved-codex/1084-bridge/
with Git blob 2d0f73921937d160137da385118964c55a8d33ea. In providers.tsv
the two retained selectors have been resolved to the pinned public sources
and IU1084Bridge was appended. Original receipts and historical manifests
are in original/. They record the state before this new proof.
The original providers were reused unchanged. Their stored objects were
checked against the provider hashes without rerunning their proofs.

With the pinned providers already built, set IU1084_PROVIDER_PATH to
their Lean search path plus the pinned Mathlib path, then run
bash check-final.sh. In the retained workspace the script detects these
locations. It builds only IU1084Final, runs leanchecker, replays its
declarations in a kernel environment made from the direct imports at
trust zero, compares the 54 named theorem declarations, then prints the
expanded statement, key definitions and 54 axiom reports. IU1084Final
imports only IU1084Bridge. The six development sections are assembled
in this single source. No separate development objects are needed.

## Verification and correspondence

All four checks exited zero. The strict Lean invocations used trust zero,
warnings as errors and disabled automatic implicit variables. The fresh
kernel checked all 54 named proofs. The complete union of their axiom
reports is propext, Classical.choice and Quot.sound. The original raw
outputs in receipts/ bind the source, script, audit, replay, manifests
and new object by digest. SHA256SUMS covers the checkpoint files.

Lines 27–121 use the ground lexical cuts and Heights.zero_code. The
measure-preserving fair split and Fubini make the exceptional code null.
The graph in the extension is built by replacement on the actual coded
random real. Its pullback agrees with the section on every input.

Lines 127–442 give the fixed-parameter argument. Haar differentiation
gives two high-density cylinders at a common depth. Translation gives a
positive overlap for every sum in their sum cylinder. Fubini on a single
measurable incidence set proves the bad section set null. Its ground
code is read by the same zero test. Every old positive condition can now
be strengthened using only a finite translated word coded in the ground.

Lines 446–680 decide the ground syntax along a decreasing sequence meeting
all old-poset dense sets in the extension and all ground prefix rosters.
Induction on the real codes identifies the upward closure with the
point-membership filter of a ground-random real. The old carrier and
order are unchanged. Its XOR with the specified first real is Cohen.

The unchanged bridge combines those two results with the earlier
same-model, disintegration, readback and preservation proofs. The function
types have the entire random-real domains. Weak maps are measurable
homomorphisms with countable fibres. The equivalence relations compare
the actual transitive name extensions. Inclusion is B ⊆ A.
