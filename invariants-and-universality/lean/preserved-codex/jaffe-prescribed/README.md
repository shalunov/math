# Jaffe §1.4, prescribed Borel subfields

This is the standard Borel, Borel equivalence relation scope of the
question about pairs (E,G) in §1.4 of arXiv:2207.14239v2. The original
definition (1.4) requires an attained maximum and minimum for every pair
of probability marginals. See evidence/Source.txt for the pinned book
statement and the source references.

```lean
import JaffePrescribed.Images
open InvariantsUniversality.InvariantChoice.Jaffe.Prescribed
#check prescribed_iff
#check prescribed_iff_images
#check pointwise_iff_images
```

For an arbitrary subfield G of the Borel sets and Borel equivalence R,
prescribed_iff proves the original all-priors strong duality condition iff

1. Every event of G is pointwise invariant under R.
2. For every ambient probability P and invariant Borel event A there
   exists a G-event S with A equal to S almost everywhere for P.

The representing event can depend on the probability. The theorem
prescribed_iff_images proves the same equivalence using equality of the
images in each ambient probability algebra. The carrier consists of
measurable event germs modulo almost-sure equality, and eventClass_eq_iff
checks the exact quotient. The inclusion for all probabilities implies
pointwise invariance by using mixtures of two point masses.

The proof uses the existing entropy chapter's allPriorsOriginalJaffeStrongDual
and its prescribed_field_saturated_event_version necessity lemma, via
original_strong_dual_gives_attained_event. Pointwise inclusion follows by
testing a coupling supported on one edge. Sufficiency uses the already
checked borel_conjecture_1_1 from Jaffe.Equivalence, whose original donor
is IUCompleteComponents1062Stock. A version under the normalized sum of
the two marginals preserves the maximizing discrepancy. The proof uses
the existing necessity lemma's conditional restrictions argument.

Public.lean checks the literal two-clause condition and the image equality
from one public import. Statement.lean also imports all of
JaffeInvariantEntropyFinal so it can unfold the original dual's definition
and check the max/min with the complete set of physical coupling laws.
Both passed with warnings treated as errors. Named.txt records stock
kernel replay of the two new proof modules.

## Reproduction and provenance

The original Conjecture 1.1 proof is preserved in the [sibling source package](../jaffe-conjecture-1-1/README.md).
The prior source commit is 8104c507d6831e08e1374524b19a3917c8a86534.
The three additional public sources in evidence/DonorBlobs.txt were
compiled unchanged in 81 seconds in the listed order. Their stock inputs,
the retained direct objects and the new objects are fingerprinted.

This source archive contains new source and receipts only. It uses the
matching prior warm Jaffe directory and warm Mathlib. With the exact retained inputs, verify the receipts without compiling:

```sh
PRESCRIBED_DONORS=/path/to/retained/prescribed-donors bash check.sh --receipts
```

With --named instead, the script checks the clients and replays the new
proof modules. If just the three extra donor objects are present in that
directory it also compiles any absent new proof modules. No fetching,
Lake build or compilation of previous proofs is performed.
