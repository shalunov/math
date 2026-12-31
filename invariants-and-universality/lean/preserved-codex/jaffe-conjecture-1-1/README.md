# Jaffe, Conjecture 1.1

The source and kernel receipts refer to shalunov/math at
4388a9a6b6d838e22aac4fea3f09a6f4bc0159d1, Source/InvariantChoice.tex,
inv:jaffe:equivalence. The pinned excerpt and the full donor manifest are
in evidence/Source.txt and evidence/Inventory.txt. The initial HOLD recorded
in the inventory was lifted for exactly those 51 missing modules. All 51
compiled in 190.5 seconds. The other 8 were reused, with all 119 direct
Mathlib objects intact. No donor source was edited.

```lean
import Jaffe.Equivalence
open InvariantsUniversality.InvariantChoice.Jaffe
#check conjecture_1_1
#check borel_conjecture_1_1
#check carried_iff
#check completed_events
```

The analytic statement produces the same coupling and the same single Borel
event for the equality and both optimality bounds. Symmetry and transitivity
give three-edge completion. Reflexivity identifies both events on every
point of the diagonal. Conversely each invariant event supplies a compatible
pair. The carried-coupling equivalence is stated using measures, including
the literal zero measure of the complement. The Borel specialization uses
IsLeast and IsGreatest at one common value. The null measurability lemma
verifies evaluation by completion for all finite laws.

proof/Public.lean checks the public signature using just Jaffe.Equivalence.
proof/Statement.lean also imports all of IUObservableCuts1052Stock to unfold
its non-exposed AnalyticPresentedSet definition for the independent expanded
presentation check. evidence/Statement.txt contains all six theorem heads
and their axiom footprints. evidence/Named.txt records incremental replay of
the new module from its checked imports.

This is a source-only archive. Warm objects are separate: the existing donor build directory and the original relative-randomness package build directory. With those exact retained inputs, run

```sh
DONOR_DIR=/path/to/retained/jaffe-donors/build bash check.sh --named
```

The script verifies fingerprints, compiles only the new Jaffe source if
absent, and checks both clients. The optional --named flag repeats kernel
replay on that single module. The defaults for BOOK, RR, ML and DROOT in
env.sh may be overridden for a matching warm installation.
