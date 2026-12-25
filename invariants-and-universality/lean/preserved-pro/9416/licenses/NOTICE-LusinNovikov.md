# Upstream source and license

The code adapted in LNInjectiveCover.lean and LNGraphs.lean was contributed by
@dbenbenn to Prove2Me and released under the Apache License, Version 2.0. Both
are retained here as proved declarations from the public Formalpedia snapshot
https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f (`919d330fa98a790175cff0dde487f3b2602b875f`).
The source repository's full Apache-2.0 text is included in LICENSE-LusinNovikov.

* Injective cover accepted proof Git blob 97aee0500cd89fa0511191de7df47c8bf3f92084:
  https://prove2.me/submissions/b7756c7d-c36e-441e-b816-2bf0dc5300bd
* Disjoint graph-cover accepted proof Git blob 850454790fd89ee2190fb6fd4140e566f70efe09:
  https://prove2.me/submissions/9461388d-77c7-4ff1-a261-20dea22e332d

Mechanics changed here: removed generated empty blueprint sections and final
server wrapper aliases, replaced umbrella Mathlib by explicit imports and
removed the exported sorry-statement dependency in favor of the accepted
injective-cover proof. The only proof-syntax changes in that accepted core are
the mechanical if_true/if_false to ite_true/ite_false renames. The accepted
derivations are not newly proved mathematics here. LNEnumerate.lean contains
the new total enumeration and joint least-index reanchoring adapters.

Mathematical attribution remains Lusin–Novikov, Kechris, Classical Descriptive
Set Theory, Theorem 18.10; the constructive decomposition proof follows
Forte Shinko's 2024 sigma-ideal argument. This port is not a proof of the
Harrington–Kechris–Louveau dichotomy or of global smooth-fiber amalgamation.
