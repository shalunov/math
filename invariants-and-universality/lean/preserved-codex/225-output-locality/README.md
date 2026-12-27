# §2.2.5 — Fixed-program output locality (scope only)

[Exact source](IU225OutputLocality.lean) establishes that an actual internal numeric result has a finite oracle cutoff. Every agreeing internally coded oracle on which the same program and input has a total result gives the same output. It uses the original model recursion traces across all opcodes; it does not supply a semidecision procedure, a measure statement, or principal extraction for the numbered corollary.

[Immutable source order](SOURCE-ORDER.tsv), [strict log](strict.log), [named kernel log](kernel.log) and [fresh axiom checks](Audit.log) are retained. No check was rerun for publication.
